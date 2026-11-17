import Http2EngineSpec

namespace Http2Spec.Interface

/-- RFC 9113 section 10.5.1: field-block processing is no longer required
    once the connection closes. A graceful finish must release the receiver's
    partial block, just as error and transport-loss transitions already do. -/
theorem finish_releases_block (ch : Choice) (c : Connection)
    (live : c.failure = none) (wasOpen : c.transportClosed = false)
    (closed : (Advance ch c .finish).2.transportClosed = true) :
    (Advance ch c .finish).2.block = none := by
  unfold Advance at closed ⊢
  simp only [live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at closed ⊢
  split at closed
  · rename_i enabled
    simp only [enabled, ↓reduceIte]
    split <;> rfl
  · simp_all

/-- The engine's own retirement erases exactly what `retire` erases for each
    identifier: the record and its content where `retirable` holds, nothing
    elsewhere. -/
theorem sweep_at (s : State) (id : Nat) :
    (sweep s).engine.streams id = (retire s id).engine.streams id ∧
    (sweep s).content id = (retire s id).content id := by
  by_cases ready : retirable s id = true
  · simp [sweep, retire, ready, Put]
  · simp [sweep, retire, ready]

/-- Cleanup cannot consume content before its delivery or an explicit failure.
    A record that is not yet retirable is kept whole. -/
theorem sweep_waits (s : State) (id : Nat) (waiting : retirable s id = false) :
    (sweep s).engine.streams id = s.engine.streams id ∧ (sweep s).content id = s.content id := by
  simp [sweep, waiting]

theorem sweep_erases (s : State) (id : Nat) (ready : retirable s id = true) :
    (sweep s).engine.streams id = ({} : Stream) ∧ (sweep s).content id = [] := by
  simp [sweep, ready]

/-- `retirable` reads one record, its content, the queues and connection
    facts; states that agree on those agree on it. -/
theorem retirable_congr (s t : State) (id : Nat)
    (record : t.engine.streams id = s.engine.streams id) (content : t.content id = s.content id)
    (role : t.engine.role = s.engine.role) (lh : t.engine.localHigh = s.engine.localHigh)
    (rh : t.engine.remoteHigh = s.engine.remoteHigh)
    (closed : t.engine.transportClosed = s.engine.transportClosed)
    (failure : t.engine.failure = s.engine.failure)
    (acked : t.engine.settingsAcked = s.engine.settingsAcked)
    (rtt : t.engine.rtt = s.engine.rtt) (now : t.engine.now = s.engine.now)
    (block : t.engine.block = s.engine.block) (wire : t.wire = s.wire)
    (events : t.events = s.events) (fields : t.processFields = s.processFields)
    (fragments : t.fragments = s.fragments) : retirable t id = retirable s id := by
  simp only [retirable, Seen, Local, record, content, role, lh, rh, closed, failure, acked, rtt,
    now, block, wire, events, fields, fragments]
  rfl

/-- After the engine's retirement nothing retirable is left: an erased record
    is idle, and every other record, with everything `retirable` reads, is
    as it was. -/
theorem swept_none_retirable (s : State) (id : Nat) : retirable (sweep s) id = false := by
  by_cases ready : retirable s id = true
  · have erased := (sweep_erases s id ready).1
    simp [retirable, erased]
  · have waiting : retirable s id = false := by simpa using ready
    have kept := sweep_waits s id waiting
    rw [retirable_congr s (sweep s) id kept.1 kept.2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl]
    exact waiting

/-- Every accepted step of the spec ends with no retirable record. -/
theorem advance_none_retirable (options : Options) (s : State) (input : Input)
    (accepted : admitted options s input = true) (id : Nat) :
    retirable (advance options s input) id = false := by
  simp only [advance, accepted, ↓reduceIte]
  exact swept_none_retirable _ id

/-- Every conforming engine retires finished streams itself: after any step
    it accepts, no stored record is retirable. The caller names no stream and
    no call can be forgotten. Keeping a closed record past this point, as
    the former model did after draining its final notice, is not a step. -/
theorem Obligations.retires {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (input : Input) (reachable : e.Reachable cfg s)
    (accepted : (e.step s input).1 = true) (id : Nat) :
    retirable (e.view (e.step s input).2) id = false := by
  obtain ⟨options, admittedAs, advanced⟩ := h.step cfg s input reachable
  rw [← advanced]
  exact advance_none_retirable options (e.view s) input (admittedAs.trans accepted) id

/-- An erased record remains RFC-closed through the existing identifier rule.
    It cannot be reopened in either direction. No tombstone is retained. -/
theorem retired_identifier_closed (s : State) (id : Nat)
    (ready : retirable s id = true) :
    (retire s id).engine.streams id = ({} : Stream) ∧
    (retire s id).content id = [] ∧
    (Lookup (retire s id).engine id).state = .closed ∧
    Fresh (retire s id).engine .send id = false ∧
    Fresh (retire s id).engine .receive id = false := by
  have below : id ≤ (if Local s.engine id then s.engine.localHigh else s.engine.remoteHigh) := by
    simp only [retirable, Bool.and_eq_true, decide_eq_true_eq] at ready
    omega
  simp only [retire, ready, ↓reduceIte]
  refine ⟨by simp [Put], by simp, ?_, ?_, ?_⟩
  · have erased : ((Put s.engine id {}).streams id).state = .idle := by simp [Put]
    exact skipped_closed (Put s.engine id {}) id erased below
  · change (0 < id && id ≤ MaxWindow &&
      (Local s.engine id && decide (s.engine.localHigh < id))) = false
    by_cases ours : Local s.engine id = true
    · simp only [ours, ↓reduceIte] at below
      simp [ours, Nat.not_lt.mpr below]
    · simp [ours]
  · change (0 < id && id ≤ MaxWindow &&
      (!Local s.engine id && decide (s.engine.remoteHigh < id))) = false
    by_cases ours : Local s.engine id = true
    · simp [ours]
    · simp only [ours, Bool.false_eq_true, ↓reduceIte] at below
      simp [ours, Nat.not_lt.mpr below]

/-- Reclamation preserves every available closed-stream policy. In particular,
    forgetting reset metadata cannot authorize an early repeated reset. The
    guard uses causal evidence for closure and elapsed RTT only for section
    5.4.2's repeated-reset restriction. -/
theorem retirement_preserves_closed_policies (s : State) (id : Nat)
    (ready : retirable s id = true) (live : s.engine.transportClosed = false)
    (message : Message) (policy : ClosedPolicy) :
    ClosedPermitted (retire s id).engine id message policy =
      ClosedPermitted s.engine id message policy := by
  have known : Seen s.engine id = true := by
    have h := ready
    simp only [retirable, live, Bool.false_and, Bool.false_or, Bool.and_eq_true] at h
    tauto
  have elapsed : (s.engine.streams id).resetAt.all
      (fun sent => sent + s.engine.rtt < s.engine.now) = true := by
    have h := ready
    simp only [retirable, live, Bool.false_and, Bool.false_or, Bool.and_eq_true] at h
    tauto
  have seenAfter : Seen (retire s id).engine id = true := by simp [retire, ready, Seen, Put]
  have raceBefore : Racing s.engine id = false := by simp [Racing, known]
  have raceAfter : Racing (retire s id).engine id = false := by simp [Racing, seenAfter]
  cases policy <;> cases message <;>
    simp only [ClosedPermitted, raceBefore, raceAfter, known, seenAfter,
      Bool.not_false, Bool.true_or, Bool.true_and]
  all_goals simp only [retire, ready, ↓reduceIte, Put]
  all_goals cases stamp : (s.engine.streams id).resetAt <;> simp_all

/-- RFC 9113 sections 5.1 and 6.7: a PING answered after retirement proves
    nothing new about an erased record, and must not store one again. The
    former transition wrote `peerSaw` into every identifier listed with the
    PING, which undid retirement permanently: the rewritten record is idle,
    so it could never be retired again. -/
theorem ping_ack_keeps_retired (ch : Choice) (c : Connection) (x id : Nat)
    (erased : c.streams id = ({} : Stream)) :
    (HandleFrame ch c .receive 0 (.pingAck x)).2.streams id = ({} : Stream) := by
  by_cases known : x ∈ c.pings
  · rw [(ping_ack_matches (ch := ch) c x).1 known]
    simp [erased]
  · rw [(ping_ack_matches (ch := ch) c x).2 known]
    exact erased

#print axioms ping_ack_keeps_retired
#print axioms sweep_at
#print axioms sweep_waits
#print axioms swept_none_retirable
#print axioms advance_none_retirable
#print axioms finish_releases_block
#print axioms Obligations.retires
#print axioms retired_identifier_closed
#print axioms retirement_preserves_closed_policies

end Http2Spec.Interface
