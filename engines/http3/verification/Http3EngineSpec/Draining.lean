import Http3EngineSpec

/-!
Draining is always available. RFC 9114 sections 6.2.1 and 7.2.4.2; RFC 9204
sections 2.1.3 and 2.2.2.

A drain has exactly one successor: the queues without the drained prefixes.
An engine that meets `Obligations` therefore accepts every drain the provider
and the world offer, from every reachable state, and the result stays within
the same capacity. After the control stream opens, or after closure, the whole
of both queues can leave. This is the draining half of the progress check:
no reachable state holds output it can never hand over. What the engine can
accept after it has drained is stated by `Output.drained_feedback_fits` and
`Output.advertised_delivery_fits`.
-/

namespace Http3Engine

private theorem drop_not_append {α : Type} {items added : List α} {count : Nat}
    (bound : count ≤ items.length) (same : items.drop count = items ++ added) : added = [] := by
  have lengths := congrArg List.length same
  simp only [List.length_drop, List.length_append] at lengths
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- The drained state. -/
def drained (s : Connection) (lowerCount upperCount : Nat) : Connection :=
  { s with lower := s.lower.drop lowerCount, upper := s.upper.drop upperCount }

private theorem core_drain {c : Config} {s next : Connection} {lowerCount upperCount : Nat}
    (valid : CoreStep c s (.drain lowerCount upperCount) next) :
    lowerCount ≤ s.lower.length ∧ upperCount ≤ s.upper.length ∧
      next = drained s lowerCount upperCount := by
  cases valid
  exact ⟨‹_›, ‹_›, rfl⟩

/-- A drain has one successor. No error outcome, wire choice or closure
notification applies to it: each of those needs output this input appended. -/
theorem drain_successor {c : Config} {s after : Connection} {lowerCount upperCount : Nat}
    (step : Step c s (.drain lowerCount upperCount) after) :
    lowerCount ≤ s.lower.length ∧ upperCount ≤ s.upper.length ∧
      after = drained s lowerCount upperCount := by
  rcases step with ⟨live, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lowerTaken, upperTaken, same, lowerBound, upperBound, _, rfl⟩
  · have core : lowerCount ≤ s.lower.length ∧ upperCount ≤ s.upper.length ∧
        intermediate = drained s lowerCount upperCount := by
      cases result with
      | core next valid => exact core_drain valid
      | escalate next id error valid _ detected _ =>
        obtain ⟨lowerBound, _, rfl⟩ := core_drain valid
        rcases detected with ⟨added, produced, member⟩
        have empty := drop_not_append lowerBound produced
        subst added
        simp at member
      | errorResponse next id r status fields sec clean valid _ detected =>
        obtain ⟨lowerBound, _, rfl⟩ := core_drain valid
        rcases detected with ⟨added, produced, member⟩
        have empty := drop_not_append lowerBound produced
        subst added
        simp at member
      | finalInsteadOfContinue next base response id fields sec body valid continued =>
        obtain ⟨lowerBound, _, rfl⟩ := core_drain valid
        have empty := drop_not_append lowerBound continued
        cases empty
      | otherOversizedStatus next id r status fields sec added valid found produced oversized =>
        obtain ⟨lowerBound, _, rfl⟩ := core_drain valid
        have empty := drop_not_append lowerBound produced
        subst added
        simp at oversized
      | cancelAfterReset id r error input => cases input
    rcases core with ⟨lowerBound, upperBound, rfl⟩
    have same : chosen = drained s lowerCount upperCount := by
      rcases choices with same | ⟨old, fresh, produced, lengths, _, rfl⟩
      · exact same
      · have empty := drop_not_append lowerBound produced
        subst old
        have none : fresh = [] := List.eq_nil_of_length_eq_zero lengths.symm
        subst fresh
        have kept : s.lower.drop lowerCount = s.lower := by simpa [drained] using produced
        simp [drained, kept]
    subst same
    refine ⟨lowerBound, upperBound, ?_⟩
    have open_ : (drained s lowerCount upperCount).closed = false := live
    simp [closeNotifications, open_]
  · cases same
    exact ⟨lowerBound, upperBound, rfl⟩

namespace Interface

theorem Output.mandatoryCharge_drop (outs : List Lower) (count : Nat) :
    Output.mandatoryCharge (outs.drop count) ≤ Output.mandatoryCharge outs :=
  Admission.charge_sublist_le _ ((List.drop_sublist count outs).filter _)

theorem Output.applicationCharge_drop (outs : List Lower) (count : Nat) :
    Output.applicationCharge (outs.drop count) ≤ Output.applicationCharge outs :=
  Admission.charge_sublist_le _ ((List.drop_sublist count outs).filter _)

theorem Output.applicationItems_drop (outs : List Lower) (count : Nat) :
    Output.applicationItems (outs.drop count) ≤ Output.applicationItems outs :=
  ((List.drop_sublist count outs).filter _).length_le

theorem Output.upper_drop (outs : List Upper) (count : Nat) :
    ((outs.drop count).map Output.upper).sum ≤ (outs.map Output.upper).sum :=
  Admission.charge_drop_le Output.upper count outs

/-- Draining never needs room. -/
theorem Output.drained_bounded {capacity : Output.Capacity} {state : Connection}
    (bounded : Output.Bounded capacity state) (lowerCount upperCount : Nat) :
    Output.Bounded capacity (drained state lowerCount upperCount) :=
  ⟨(Output.applicationCharge_drop _ _).trans bounded.1,
    (Nat.add_le_add_right (Output.mandatoryCharge_drop _ _) _).trans bounded.2.1,
    (Output.upper_drop _ _).trans bounded.2.2.1, bounded.2.2.2.1,
    (Output.applicationItems_drop _ _).trans bounded.2.2.2.2.1,
    ((List.drop_sublist _ _).length_le.trans bounded.2.2.2.2.2)⟩

/-- From every reachable state the engine takes every drain the spec permits,
and reaches exactly the drained state. No room, credit or poll is assumed
beyond the offered drain itself. -/
theorem Obligations.reachable_drains {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st) (lowerCount upperCount : Nat)
    (lowerBound : lowerCount ≤ (impl.view st).lower.length)
    (upperBound : upperCount ≤ (impl.view st).upper.length)
    (started : (impl.view st).closed = false → (impl.view st).localControl = none →
      ∀ out ∈ (impl.view st).lower.take lowerCount, StartupOutput out) :
    ∃ next, impl.step st (.drain lowerCount upperCount) = some next ∧
      impl.Reachable trust config next ∧
      impl.view next = drained (impl.view st) lowerCount upperCount ∧
      Output.Bounded (impl.capacity next) (impl.view next) := by
  have permitted : Step config (impl.view st) (.drain lowerCount upperCount)
      (drained (impl.view st) lowerCount upperCount) :=
    Or.inr ⟨lowerCount, upperCount, rfl, lowerBound, upperBound, started, rfl⟩
  have prepared := ob.prepareComplete config st (.drain lowerCount upperCount) _ valid reachable trivial permitted
  cases plan : impl.prepare st (.drain lowerCount upperCount) with
  | none => simp [plan] at prepared
  | some plan' =>
    have sound := ob.prepareSound config st _ plan' valid reachable plan
    have result := (drain_successor sound.1).2.2
    have bounded : Output.Bounded (impl.capacity st) (impl.view (impl.commit st (.drain lowerCount upperCount))) := by
      rw [result]
      exact Output.drained_bounded (ob.reachableBounded config st valid reachable) _ _
    have reserved := (Output.reserve_iff_bounded sound.2.1).2 bounded
    have taken : impl.step st (.drain lowerCount upperCount) =
        some (impl.commit st (.drain lowerCount upperCount)) := by
      simp [Engine.step, Engine.submit, plan, reserved]
    exact ⟨_, taken, .step _ reachable taken, result, by rw [sound.2.2]; exact bounded⟩

/-- Once the control stream is open, or the connection has closed, the whole
of both queues drains in one step. -/
theorem Obligations.reachable_drains_all {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st)
    (started : (impl.view st).closed = true ∨ (impl.view st).localControl ≠ none) :
    ∃ next, impl.step st (.drain (impl.view st).lower.length (impl.view st).upper.length) = some next ∧
      impl.Reachable trust config next ∧
      (impl.view next).lower = [] ∧ (impl.view next).upper = [] := by
  obtain ⟨next, taken, reached, view, _⟩ := ob.reachable_drains config st valid reachable
    (impl.view st).lower.length (impl.view st).upper.length (Nat.le_refl _) (Nat.le_refl _)
    (by
      intro live control
      rcases started with closed | control'
      · rw [closed] at live; cases live
      · exact absurd control control')
  exact ⟨next, taken, reached, by simp [view, drained], by simp [view, drained]⟩

/-- Before the control stream opens, the permitted startup prefix drains. The
control-open request is in that prefix, so the provider always receives it. -/
theorem Obligations.reachable_drains_startup {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st) :
    ∃ next, impl.step st (.drain (startupPrefix (impl.view st).lower) 0) = some next ∧
      impl.Reachable trust config next ∧
      impl.view next = drained (impl.view st) (startupPrefix (impl.view st).lower) 0 := by
  obtain ⟨next, taken, reached, view, _⟩ := ob.reachable_drains config st valid reachable
    (startupPrefix (impl.view st).lower) 0 (startupPrefix_length _) (Nat.zero_le _)
    (fun _ _ => startupPrefix_permitted _ _ (Nat.le_refl _))
  exact ⟨next, taken, reached, view⟩

/-- The capacity is fixed when the engine starts. No input sequence, from the
peer or the world, changes it. -/
theorem Obligations.reachable_capacity {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st) :
    ∃ n, impl.capacity st = impl.capacity (impl.start config n) := by
  induction reachable with
  | start n _ _ _ _ => exact ⟨n, rfl⟩
  | @step before next event reached taken ih =>
    obtain ⟨n, same⟩ := ih
    refine ⟨n, ?_⟩
    unfold Engine.step Engine.submit at taken
    cases prepared : impl.prepare before event with
    | none => simp [prepared] at taken
    | some plan =>
      simp only [prepared] at taken
      by_cases reserved : Output.reserve (impl.capacity before) (impl.view before) plan = true
      · simp only [reserved, ite_true, Option.some.injEq] at taken
        subst next
        rw [(ob.prepareSound config before event plan valid reached prepared).2.2, same]
      · simp [reserved] at taken

/-- Memory bound for the queues and owned metadata: in every reachable state
the application output, the mandatory output with deferred control frames and
QPACK feedback, the upper deliveries and the sender's outstanding sections are
within the capacity the engine started with. -/
theorem Obligations.reachable_within_start {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st) :
    ∃ n, Output.Bounded (impl.capacity (impl.start config n)) (impl.view st) := by
  obtain ⟨n, same⟩ := ob.reachable_capacity config st valid reachable
  exact ⟨n, same ▸ ob.reachableBounded config st valid reachable⟩

#print axioms Obligations.reachable_within_start
#print axioms drain_successor
#print axioms Obligations.reachable_drains
#print axioms Obligations.reachable_drains_all
#print axioms Obligations.reachable_drains_startup

end Interface

end Http3Engine
