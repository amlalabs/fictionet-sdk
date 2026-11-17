import IpEngineSpec

/-! Preservation at the actual public operations. Packet congestion is the
explicit `Admitted.congested` rule; queue transfers are ordinary transitions.
The security service has its own SA state and `IpsecReceive`/`IpsecSend`
relations, rather than permission to modify an IP machine arbitrarily. -/

namespace IpSpec.Interface

theorem Obligations.receive_preserves {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (reachable : e.Reachable cfg s) {output : Output}
    (taken : e.receive s = some (output, after)) :
    Transition cfg (e.view s) .takeReceived (e.view after) ∧
      ProducesUpper (e.view s) output (e.view after) ∧ e.Reachable cfg after := by
  unfold Engine.receive at taken
  cases peek : e.peekReceived s with
  | none => simp [peek] at taken
  | some head =>
    rw [peek] at taken
    obtain ⟨next, stepped, same⟩ := Option.map_eq_some_iff.mp taken
    cases same
    have transition := (o.step_sound cfg s .takeReceived after reachable stepped).upper
      (by simp [Message.lower])
    have queue := o.peekReceived cfg s reachable
    have head : (e.view s).received.head? = some output := queue.symm.trans peek
    cases contents : (e.view s).received with
    | nil => simp [contents] at head
    | cons first rest =>
      have eq : first = output := by simpa [contents] using head
      subst first
      have proof := o.receive cfg reachable
      rw [contents] at proof
      obtain ⟨t, result, produced, _⟩ := proof
      rw [show e.receive s = some (output, after) from by
        simp [Engine.receive, peek, stepped]] at result
      cases result
      exact ⟨transition, produced, .step s after .takeReceived reachable stepped⟩

theorem Obligations.transmit_preserves {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (reachable : e.Reachable cfg s) {frame : Frame}
    (taken : e.transmit s = some (frame, after)) :
    Transition cfg (e.view s) .takeTransmitted (e.view after) ∧
      ProducesLower (e.view s) frame (e.view after) ∧ e.Reachable cfg after := by
  unfold Engine.transmit at taken
  cases peek : e.peekTransmitted s with
  | none => simp [peek] at taken
  | some head =>
    rw [peek] at taken
    obtain ⟨next, stepped, same⟩ := Option.map_eq_some_iff.mp taken
    cases same
    have transition := (o.step_sound cfg s .takeTransmitted after reachable stepped).upper
      (by simp [Message.lower])
    have queue := o.peekTransmitted cfg s reachable
    have head : (e.view s).transmitted.head? = some frame := queue.symm.trans peek
    cases contents : (e.view s).transmitted with
    | nil => simp [contents] at head
    | cons first rest =>
      have eq : first = frame := by simpa [contents] using head
      subst first
      have proof := o.transmit cfg reachable
      rw [contents] at proof
      obtain ⟨t, result, produced, _⟩ := proof
      rw [show e.transmit s = some (frame, after) from by
        simp [Engine.transmit, peek, stepped]] at result
      cases result
      exact ⟨transition, produced, .step s after .takeTransmitted reachable stepped⟩

/-- Every successful input is an ordinary transition with reserved storage,
or precisely the named congestion drop of an otherwise enabled packet. -/
theorem Obligations.input_preserves {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (reachable : e.Reachable cfg s) (input : LinkInput)
    (taken : e.input s input = some after) :
    ((Transition cfg (e.view s) input.message (e.view after) ∧
        (e.view after).storage ≤ cfg.stateBudget) ∨
      (e.view after = e.view s ∧
        (∃ t, Transition cfg (e.view s) input.message t) ∧
        ¬ ∃ t, Transition cfg (e.view s) input.message t ∧ t.storage ≤ cfg.stateBudget)) ∧
      e.Reachable cfg after := by
  obtain ⟨admitted, next⟩ := (o.input cfg reachable input).1 after taken
  refine ⟨?_, next⟩
  generalize e.view s = before at admitted ⊢
  generalize e.view after = result at admitted ⊢
  cases admitted with
  | accept step fits => exact Or.inl ⟨step, fits⟩
  | congested _ enabled full => exact Or.inr ⟨rfl, enabled, full⟩

#print axioms Obligations.receive_preserves
#print axioms Obligations.transmit_preserves
#print axioms Obligations.input_preserves

end IpSpec.Interface
