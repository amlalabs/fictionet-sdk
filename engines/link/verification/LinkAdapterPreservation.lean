import LinkAdapters

/-! Policy observations are related to actual core observations. Suppressed
requests are network loss; row-refusal reports describe an unconsumed send.
Neither is an extra transition of the RFC engine. -/

namespace LinkAdapters

open LinkEngineSpec

/-- Only core observations cross the RFC engine's output boundary. -/
def forwarded : Option AdapterOutput → List Output
  | some (.core o) => [o]
  | _ => []

theorem observe_forwarded (probes : Nat) (s : State) (counts : Counts)
    (o : Option Output) {output : Output}
    (seen : (observe probes s counts o).1 = some output) : o = some output := by
  by_cases same : (observe probes s counts o).1 = o
  · exact same.symm.trans seen
  · obtain ⟨_, _, _, _, _, _, suppressed⟩ := observe_suppressed probes s counts o same
    rw [suppressed] at seen
    cases seen

theorem settle_run_bounded (probes : Nat) (s : GiveUp) (c : Choices) :
    ∃ actions observations,
      Run s.engine actions observations (settle probes s c).engine ∧
      actions.length ≤ 1 := by
  obtain ⟨actions, observations, run, shape⟩ := settle_run probes s c
  refine ⟨actions, observations, run, ?_⟩
  rcases shape with rfl | ⟨_, rfl⟩ <;> simp

/-- The forwarded observation comes from the first core step. The only
extra work in the core run is at most one higher-layer advice attempt. -/
theorem giveUp_preserves (probes : Nat) (s : GiveUp) (a : Action) (c : Choices) :
    ∃ core advice observations,
      Run s.engine (a :: advice) (core :: observations) (giveUpStep probes s a c).2.engine ∧
      advice.length ≤ 1 ∧
      ((giveUpStep probes s a c).1.toList).Sublist ((core :: observations).filterMap id) := by
  obtain ⟨advice, observations, tail, bound⟩ := settle_run_bounded probes
    ⟨(step s.engine a c).2, (observe probes (step s.engine a c).2 s.counts
      (step s.engine a c).1).2⟩ c
  refine ⟨(step s.engine a c).1, advice, observations, .cons ⟨c, rfl⟩ tail, bound, ?_⟩
  cases seen : (giveUpStep probes s a c).1 with
  | none => simp
  | some o =>
    have source := observe_forwarded probes (step s.engine a c).2 s.counts
      (step s.engine a c).1 seen
    simp only [source, List.filterMap_cons, id_eq, Option.toList_some]
    exact List.Sublist.cons_cons _ (List.nil_sublist _)

theorem refusedSend_forwarded (s : State) (a : Action) (c : Choices) :
    forwarded (refusedSend s a c) = [] := by
  unfold refusedSend
  dsimp only
  split
  · cases a <;> rfl
  · rfl

/-- An adapter step projects to at most two real engine steps and preserves
the order and identity of every forwarded output. -/
theorem stacked_preserves (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices) :
    ∃ actions observations,
      Run s.inner.engine actions observations (dropWhenFullStep probes s a c).2.inner.engine ∧
      actions.length ≤ 2 ∧
      (forwarded (dropWhenFullStep probes s a c).1).Sublist (observations.filterMap id) := by
  unfold dropWhenFullStep
  split
  · exact ⟨[], [], .nil _, by simp, by simp [forwarded]⟩
  · split
    · exact ⟨[], [], .nil _, by simp, by simp only [refusedSend_forwarded]; rfl⟩
    · obtain ⟨core, advice, observations, run, bound, outputs⟩ := giveUp_preserves probes s.inner a c
      refine ⟨a :: advice, core :: observations, run, by simp only [List.length_cons]; omega, ?_⟩
      have same : forwarded ((giveUpStep probes s.inner a c).1.map AdapterOutput.core) =
          (giveUpStep probes s.inner a c).1.toList := by
        cases (giveUpStep probes s.inner a c).1 <;> rfl
      rw [same]
      exact outputs

/-- Every row-refusal report is justified by exact post-collection room
checks, returns the original packet, and retains the wrapped state. -/
theorem refusedSend_iff (s : State) (a : Action) (c : Choices) (o : AdapterOutput) :
    refusedSend s a c = some o ↔
      roomOut s a c ∧ ¬ roomRows s a c ∧
        ((∃ packet, a = .send4 packet ∧ o = .noRow4 packet) ∨
         (∃ packet, a = .send6 packet ∧ o = .noRow6 packet)) := by
  cases a <;> simp [refusedSend, roomOut, roomRows, ite_eq_iff]
  all_goals intro _ _; exact eq_comm

/-- With both exact room checks, admission takes the entire action. -/
theorem room_admits (s : State) (a : Action) (c : Choices)
    (output : roomOut s a c) (rows : roomRows s a c) :
    step s a c = effects s a c := by
  cases a <;> simp_all [step, roomOut, roomRows]

/-- Row pressure is the existing engine's busy result for an upper send;
the adapter report does not pretend to be an RFC engine output. -/
theorem row_refusal_core (s : State) (a : Action) (c : Choices) (o : AdapterOutput)
    (refused : refusedSend s a c = some o) :
    Transition s a (some .busy) s := by
  obtain ⟨output, rows, shape⟩ := (refusedSend_iff s a c o).mp refused
  refine ⟨c, ?_⟩
  rcases shape with ⟨packet, rfl, _⟩ | ⟨packet, rfl, _⟩ <;>
    simp_all [step, roomOut, roomRows, Action.trusted]

/-- Local packet-return reports can arise only from the checked refusal
branch. In particular they cannot be fabricated by observing a core output. -/
theorem stacked_refusal (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices)
    (o : AdapterOutput) (localReport : forwarded (some o) = [])
    (reported : (dropWhenFullStep probes s a c).1 = some o) :
    refusedSend s.inner.engine a c = some o ∧
      (dropWhenFullStep probes s a c).2.inner = s.inner ∧
      Transition s.inner.engine a (some .busy) s.inner.engine := by
  by_cases full : (peerInput a && (step s.inner.engine a c).1 == some .full) = true
  · simp [dropWhenFullStep, full] at reported
  · by_cases row : (refusedSend s.inner.engine a c).isSome = true
    · simp only [dropWhenFullStep, ite_eq_right full, ite_eq_left row] at reported
      exact ⟨reported, by simp [dropWhenFullStep, full, row, recordDrop],
        row_refusal_core _ _ _ _ reported⟩
    · simp only [dropWhenFullStep, ite_eq_right full, ite_eq_right row] at reported
      obtain ⟨output, _, same⟩ := Option.map_eq_some_iff.mp reported
      subst o
      cases localReport

/-- A trace records actual adapter results, including local refusal reports.
Those reports remain separate from the RFC engine's observation type. -/
inductive Trace (probes : Nat) : DropWhenFull → List (Option AdapterOutput) → DropWhenFull → Prop
  | nil (s) : Trace probes s [] s
  | cons {s t u outputs} (a : Action) (c : Choices) (o : Option AdapterOutput) :
      dropWhenFullStep probes s a c = (o, t) →
      Trace probes t outputs u → Trace probes s (o :: outputs) u

/-- End-to-end preservation includes the visible output trace, rather than
only final-state reachability. No output can be invented or reordered. -/
theorem trace_preserves {probes : Nat} {s t : DropWhenFull}
    {outputs : List (Option AdapterOutput)} (trace : Trace probes s outputs t) :
    ∃ actions observations, Run s.inner.engine actions observations t.inner.engine ∧
      actions.length ≤ 2 * outputs.length ∧
      (outputs.flatMap forwarded).Sublist (observations.filterMap id) := by
  induction trace with
  | nil => exact ⟨[], [], .nil _, by simp, by simp⟩
  | @cons s t u outputs a c o next rest ih =>
    obtain ⟨actions, observations, first, bound, visible⟩ := stacked_preserves probes s a c
    rw [next] at first visible
    obtain ⟨tailActions, tailObservations, tail, tailBound, tailVisible⟩ := ih
    refine ⟨actions ++ tailActions, observations ++ tailObservations,
      LinkCapacity.run_append first tail, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simpa only [List.flatMap_cons, List.filterMap_append] using visible.append tailVisible

theorem Trace.execution {probes : Nat} {s t : DropWhenFull}
    {outputs : List (Option AdapterOutput)} (trace : Trace probes s outputs t) :
    Execution probes s t := by
  induction trace with
  | nil s => exact .nil s
  | cons a c o next _ ih => exact .cons a c (congrArg Prod.snd next) ih

/-- Starting at the real constructor closes output preservation together
with the existing core and adapter memory bounds, for every event trace. -/
theorem initialized_trace_preserves {probes : Nat} {config : Config} {c : Choices}
    {t : DropWhenFull} {outputs : List (Option AdapterOutput)} (valid : config.Valid)
    (trace : Trace probes (start config c) outputs t) :
    ∃ actions observations,
      Run (start config c).inner.engine actions observations t.inner.engine ∧
      actions.length ≤ 2 * outputs.length ∧
      (outputs.flatMap forwarded).Sublist (observations.filterMap id) ∧
      CountersBounded probes t.inner ∧
      workReserve t.inner.engine ≤ t.inner.engine.config.workCapacity ∧
      t.inner.engine.out.length ≤ t.inner.engine.config.outputCapacity := by
  obtain ⟨actions, observations, run, bound, visible⟩ :=
    trace_preserves (s := start config c) trace
  obtain ⟨counters, work, output⟩ :=
    initialized_execution_memory (probes := probes) (config := config) (c := c) valid
      (Trace.execution trace)
  exact ⟨actions, observations, run, bound, visible, counters, work, output⟩

#print axioms giveUp_preserves
#print axioms stacked_preserves
#print axioms refusedSend_iff
#print axioms room_admits
#print axioms row_refusal_core
#print axioms stacked_refusal
#print axioms trace_preserves
#print axioms initialized_trace_preserves

end LinkAdapters
