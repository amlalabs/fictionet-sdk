import SshCapacity

/-! Finite draining and clock progress. This is a no-deadlock property;
response liveness still requires the scheduling obligations of ConformingRun. -/

namespace SshSpec.Progress

/-- Actual nonempty drain transitions, with neither empty polling nor
application refusal counted as progress. -/
def Drain (c : Config) (s t : State) : Prop :=
  (∃ out tail, s.output = out :: tail ∧
    Transition c s .drainTransport (.transport (some out)) t) ∨
  (∃ out tail, s.notices = out :: tail ∧
    Transition c s .drainNotice (.notice (some out)) t)

theorem drain_outputs (c : Config) (valid : c.Valid) (s : State) :
    Relation.ReflTransGen (Drain c) s { s with output := [] } := by
  generalize head : s.output = outs
  induction outs generalizing s with
  | nil =>
    have same : { s with output := [] } = s := by cases s; simp_all
    rw [same]
  | cons out tail ih =>
    have first : Drain c s { s with output := tail } :=
      Or.inl ⟨out, tail, head,
        by simpa [observe, head] using
          Transition.step _ _ _ valid (EngineStep.drainTransport s out tail head)⟩
    exact (Relation.ReflTransGen.single first).trans (ih _ rfl)

theorem drain_notices (c : Config) (valid : c.Valid) (s : State) :
    Relation.ReflTransGen (Drain c) s { s with notices := [] } := by
  generalize head : s.notices = notices
  induction notices generalizing s with
  | nil =>
    have same : { s with notices := [] } = s := by cases s; simp_all
    rw [same]
  | cons out tail ih =>
    have first : Drain c s { s with notices := tail } :=
      Or.inr ⟨out, tail, head,
        by simpa [observe, head] using
          Transition.step _ _ _ valid (EngineStep.drainNotice s out tail head)⟩
    exact (Relation.ReflTransGen.single first).trans (ih _ rfl)

/-- Drain every committed output and notice, including after close. -/
theorem drain_all (c : Config) (valid : c.Valid) (s : State) :
    Relation.ReflTransGen (Drain c) s { s with output := [], notices := [] } :=
  (drain_outputs c valid s).trans (drain_notices c valid _)

theorem tick_now (c : Config) (s : State) (elapsed : Nat) :
    (tick c s elapsed).now = s.now + elapsed := by
  unfold tick
  dsimp only
  split
  · unfold disconnect; split <;> rfl
  · split <;> rfl

/-- Every reachable state drains in finitely many actual drain steps.
It then either has terminated, with no undelivered outputs, or accepts a
positive clock tick that advances time. No application command, empty
poll, or zero-length tick is used to witness progress. -/
theorem reachable_drain_then_tick (c : Config) (valid : c.Valid) (s : State)
    (_reachable : Capacity.Steps c (initial c) s) :
    ∃ t, Relation.ReflTransGen (Drain c) s t ∧ t.output = [] ∧ t.notices = [] ∧
      ((t.closed = true) ∨
        ∃ u, Transition c t (.tick 1) .none u ∧ t.now < u.now) := by
  let t := { s with output := [], notices := [] }
  refine ⟨t, drain_all c valid s, rfl, rfl, ?_⟩
  by_cases closed : t.closed = true
  · exact Or.inl closed
  · have live : t.closed = false := by cases h : t.closed <;> simp_all
    refine Or.inr ⟨tick c t 1,
      Transition.step _ _ _ valid (EngineStep.tick t 1 live), ?_⟩
    rw [tick_now]
    exact Nat.lt_succ_self _

#print axioms reachable_drain_then_tick

end SshSpec.Progress
