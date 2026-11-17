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

/-- Reclamation is independent of receiver choices and cannot become busy:
    it produces no new work. -/
theorem retirement_step (options : Options) (s : State) (id : Nat) :
    admitted options s (.retire id) = true ∧
    advance options s (.retire id) = retire s id := by
  simp [admitted, Input.localSubmission, advance, proposed, Input.peerDriven, attempted]

/-- Cleanup cannot consume content before its delivery or an explicit failure.
    An ineligible retirement leaves the entire state unchanged. -/
theorem retirement_waits (options : Options) (s : State) (id : Nat)
    (waiting : retirable s id = false) :
    advance options s (.retire id) = s := by
  rw [(retirement_step options s id).2]
  simp [retire, waiting]

/-- Every conforming engine removes the complete record on a ready retirement
    call. The result specifies all other state as well, including connection
    credit, queues, and the high-water marks that forbid identifier reuse. -/
theorem Obligations.retire {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (id : Nat) (reachable : e.Reachable cfg s)
    (ready : retirable (e.view s) id = true) :
    (e.step s (.retire id)).1 = true ∧
    e.view (e.step s (.retire id)).2 =
      { e.view s with
        engine := Put (e.view s).engine id {}
        content := fun other => if other = id then [] else (e.view s).content other } := by
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s (.retire id) reachable
  have step := retirement_step options (e.view s) id
  exact ⟨accepted.symm.trans step.1, by
    rw [← advanced, step.2, Http2Spec.Interface.retire, ready]; rfl⟩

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

/-- Retaining the closed record, as the former model did after draining its
    final notice, is rejected by the repaired contract for every engine. -/
theorem retaining_closed_record_rejected {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (id : Nat) (reachable : e.Reachable cfg s)
    (ready : retirable (e.view s) id = true)
    (stored : (e.view s).engine.streams id ≠ ({} : Stream)) :
    e.view (e.step s (.retire id)).2 ≠ e.view s := by
  intro unchanged
  have removed := (h.retire cfg s id reachable ready).2
  rw [unchanged] at removed
  exact stored (by simpa [Put] using congrArg (fun state => state.engine.streams id) removed)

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
#print axioms retirement_step
#print axioms retirement_waits
#print axioms finish_releases_block
#print axioms Obligations.retire
#print axioms retired_identifier_closed
#print axioms retirement_preserves_closed_policies
#print axioms retaining_closed_record_rejected

end Http2Spec.Interface
