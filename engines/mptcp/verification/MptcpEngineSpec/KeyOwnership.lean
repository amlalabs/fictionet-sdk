import MptcpEngineSpec

namespace MptcpEngine.KeyOwnership

open MptcpSpec MptcpEngine

def OwnsKey (s : State) : Prop :=
  s.phase ≠ .closed ∧ s.phase ≠ .listen ∧ s.phase ≠ .tcp

theorem closeConnection_unowned (s : State) (unowned : ¬ OwnsKey s) :
    closeConnection s = s := by
  cases phase : s.phase <;> simp_all [OwnsKey, closeConnection]

theorem closeConnection_key (s : State) : (closeConnection s).localKey = s.localKey := by
  unfold closeConnection
  split <;> rfl

theorem closeConnection_ownership (s : State) (after : OwnsKey (closeConnection s)) :
    OwnsKey s ∧ (closeConnection s).localKey = s.localKey := by
  refine ⟨?_, closeConnection_key s⟩
  by_contra unowned
  rw [closeConnection_unowned s unowned] at after
  exact unowned after

theorem retire_identity (s : State) :
    (retire s).phase = s.phase ∧ (retire s).localKey = s.localKey := by
  unfold retire
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem finish_ownership (s : State) (after : OwnsKey (finish s)) :
    OwnsKey s ∧ (finish s).localKey = s.localKey := by
  have held := closeConnection_ownership (retire s) after
  refine ⟨?_, ?_⟩
  · simpa only [OwnsKey, (retire_identity s).1] using held.1
  · exact held.2.trans (retire_identity s).2

theorem closed_fast_close_rejected (random : RandomSource) (s : State) (id : Nat)
    (closed : s.phase = .closed) : ¬ Allowed random s (.fastClose (.ack id)) := by
  intro accepted
  exact accepted.1 closed

theorem recovery_requires_key (random : RandomSource) (s : State) (id : Nat)
    (accepted : Allowed random s (.recoverSingle id)) : OwnsKey s :=
  ⟨accepted.1, accepted.2.1, accepted.2.2.1⟩

theorem listener_drops_non_syn (random : RandomSource) (s : State) (r : Segment) (keep : Bool)
    (listening : s.phase = .listen) (notSyn : (r.syn && !r.ack) = false) :
    receive random s r keep = s := by
  simp only [receive, listening, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, notSyn]
  rfl

theorem closed_path_cleanup (random : RandomSource) (s : State) (id : Nat)
    (closed : s.phase = .closed) :
    (act random s (.pathClosed id)).phase = .closed ∧
    (act random s (.pathClosed id)).localKey = s.localKey := by
  dsimp only [act]
  split
  · exact ⟨closed, rfl⟩
  · simp only [putPath, closed, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact ⟨trivial, trivial⟩

theorem finished_closed_cleanup (random : RandomSource) (s : State) (id : Nat)
    (closed : s.phase = .closed) :
    (finish (act random s (.pathClosed id))).phase = .closed := by
  have identity := closed_path_cleanup random s id closed
  unfold finish
  simp [closeConnection, (retire_identity _).1, identity.1]

#print axioms closeConnection_unowned
#print axioms closeConnection_ownership
#print axioms retire_identity
#print axioms finish_ownership
#print axioms closed_fast_close_rejected
#print axioms recovery_requires_key
#print axioms listener_drops_non_syn
#print axioms closed_path_cleanup
#print axioms finished_closed_cleanup

end MptcpEngine.KeyOwnership
