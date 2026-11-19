import Http3EngineSpec.Draining

namespace Http3Engine

private theorem unchanged_append {α : Type} {old added : List α}
    (same : old = old ++ added) : added = [] := by
  have lengths := congrArg List.length same
  simp only [List.length_append] at lengths
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Advancing the clock has no optional response or wire alternative. Push
expiry is a separate event and is not silently discharged by this theorem. -/
theorem tick_successor {c : Config} {s after : Connection} {now : Nat}
    (step : Step c s (.tick now) after) : after = { s with now := now } := by
  rcases step with ⟨live, _, intermediate, chosen, result, choices, rfl⟩ | ⟨_, _, drain, _⟩
  · have core : intermediate = { s with now := now } := by
      cases result with
      | core next valid => cases valid; rfl
      | escalate next id error valid _ detected _ =>
        cases valid
        obtain ⟨added, produced, member⟩ := detected
        have empty := unchanged_append produced
        subst added
        simp at member
      | errorResponse next id r status fields sec clean valid _ detected =>
        cases valid
        obtain ⟨added, produced, member⟩ := detected
        have empty := unchanged_append produced
        subst added
        simp at member
      | finalInsteadOfContinue next base response id fields sec body valid continued =>
        cases valid
        have empty := unchanged_append continued
        cases empty
      | otherOversizedStatus next id r status fields sec added valid found produced oversized =>
        cases valid
        have empty := unchanged_append produced
        subst added
        simp at oversized
      | cancelAfterReset id r error input => cases input
    subst core
    have same : chosen = { s with now := now } := by
      rcases choices with same | ⟨old, fresh, produced, lengths, _, rfl⟩
      · exact same
      · have empty := unchanged_append produced
        subst old
        have empty' : fresh = [] := List.eq_nil_of_length_eq_zero lengths.symm
        subst fresh
        simp
    subst same
    simp [closeNotifications, live]
  · cases drain

namespace Interface

/-- An enabled tick cannot be refused for storage, even with full queues.
The proof uses the actual committed successor and the existing queue bound. -/
theorem Obligations.reachable_ticks {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {c : Config} {st : σ} (valid : ConfigValid c)
    (reachable : impl.Reachable trust c st) (now : Nat) (clock : now < 2 ^ 64)
    (live : (impl.view st).closed = false)
    (enabled : InputReady c (impl.view st) (.tick now))
    (monotone : (impl.view st).now ≤ now) :
    ∃ next, impl.step st (.tick now) = some next ∧
      impl.Reachable trust c next ∧ impl.view next = { impl.view st with now := now } := by
  have permitted : Step c (impl.view st) (.tick now) { impl.view st with now := now } := by
    refine Or.inl ⟨live, enabled, _, _, .core _ (.tick _ now monotone), Or.inl rfl, ?_⟩
    simp [closeNotifications, live]
  have prepared := ob.prepareComplete c st (.tick now) _ valid reachable clock permitted
  cases plan : impl.prepare st (.tick now) with
  | none => simp [plan] at prepared
  | some plan' =>
    have sound := ob.prepareSound c st _ plan' valid reachable plan
    have view := tick_successor sound.1
    have bounded : Output.Bounded (impl.capacity st) (impl.view (impl.commit st (.tick now))) := by
      rw [view]
      exact ob.reachableBounded c st valid reachable
    have reserved := (Output.reserve_iff_bounded sound.2.1).2 bounded
    have taken : impl.step st (.tick now) = some (impl.commit st (.tick now)) := by
      simp [Engine.step, Engine.submit, plan, reserved]
    exact ⟨_, taken, .step _ reachable taken, view⟩

/-- Drain every currently permitted output, including the startup prefix,
then advance to a strictly later time. This is a real clock transition, not
an existence claim witnessed solely by a zero-length drain. It does not claim
that expiry or arbitrary peer input is accepted. -/
theorem Obligations.reachable_drain_then_tick {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {c : Config} {st : σ} (valid : ConfigValid c)
    (reachable : impl.Reachable trust c st) (now : Nat) (clock : now < 2 ^ 64)
    (live : (impl.view st).closed = false)
    (enabled : InputReady c (impl.view st) (.tick now))
    (later : (impl.view st).now < now) :
    ∃ final,
      impl.run st [.drain (lowerAllowance (impl.view st)) (impl.view st).upper.length, .tick now] = some final ∧
      impl.Reachable trust c final ∧
      (impl.view final).now = now ∧
      (impl.view final).upper = [] := by
  classical
  obtain ⟨drainedState, taken, reached, view, _⟩ := ob.reachable_drains c st valid reachable
    (lowerAllowance (impl.view st)) (impl.view st).upper.length
    (lowerAllowance_length _) (Nat.le_refl _)
    (by
      intro live' control
      simp only [lowerAllowance, live', control, and_self, ite_true]
      exact startupPrefix_permitted _ _ (Nat.le_refl _))
  have live' : (impl.view drainedState).closed = false := by simpa [view, drained] using live
  have enabled' : InputReady c (impl.view drainedState) (.tick now) := by
    simpa [view, drained, InputReady] using enabled
  have monotone : (impl.view drainedState).now ≤ now := by
    simpa [view, drained] using Nat.le_of_lt later
  obtain ⟨final, ticked, finalReachable, finalView⟩ := ob.reachable_ticks valid reached now clock live' enabled' monotone
  refine ⟨final, ?_, finalReachable, ?_, ?_⟩
  · simp [Engine.run, taken, ticked]
  · simp [finalView]
  · simp [finalView, view, drained]

#print axioms Obligations.reachable_ticks
#print axioms Obligations.reachable_drain_then_tick

end Interface

#print axioms tick_successor

end Http3Engine
