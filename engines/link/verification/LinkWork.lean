import HistoryCapacity

/-! Work at the admission boundary. These are operational counts of raw
transition evaluations and collector invocations, not a unit-cost model
of an entire raw transition. Option framing has its own byte traversal
bound in Link.Nd.scanOptions_work. -/

namespace LinkWork

open LinkEngineSpec

/-- The recursive admission computation, with every attempted raw action
and every collector invocation visible, including refused attempts. -/
inductive CollectionEval (a : Action) (c : Choices) :
    Nat → State → State → Nat → Nat → Prop where
  | zero (s) : CollectionEval a c 0 s s 0 0
  | fits (fuel s)
      (room : workReserve (rawEffects s a c).2 ≤ (rawEffects s a c).2.config.workCapacity) :
      CollectionEval a c (fuel + 1) s s 1 0
  | collect {fuel s t evaluations collections}
      (full : ¬workReserve (rawEffects s a c).2 ≤ (rawEffects s a c).2.config.workCapacity)
      (tail : CollectionEval a c fuel (collectOne s) t evaluations collections) :
      CollectionEval a c (fuel + 1) s t (evaluations + 1) (collections + 1)

/-- The operational relation computes the actual admission function. -/
theorem collection_eval_total (a : Action) (c : Choices) (fuel : Nat) (s : State) :
    ∃ evaluations collections,
      CollectionEval a c fuel s (collectFor fuel s a c) evaluations collections ∧
      evaluations ≤ fuel ∧ collections ≤ evaluations := by
  induction fuel generalizing s with
  | zero => exact ⟨0, 0, .zero s, by omega, by omega⟩
  | succ fuel ih =>
    rw [collectFor]
    split
    · rename_i room
      exact ⟨1, 0, .fits fuel s room, by omega, by omega⟩
    · rename_i full
      obtain ⟨evaluations, collections, tail, bound, fewer⟩ := ih (collectOne s)
      exact ⟨evaluations + 1, collections + 1, .collect full tail, by omega, by omega⟩

theorem collection_eval_result {a : Action} {c : Choices} {fuel : Nat} {s t : State}
    {evaluations collections : Nat}
    (run : CollectionEval a c fuel s t evaluations collections) :
    t = collectFor fuel s a c ∧ evaluations ≤ fuel ∧ collections ≤ evaluations := by
  induction run with
  | zero => exact ⟨by simp [collectFor], by omega, by omega⟩
  | fits fuel s room => exact ⟨by simp [collectFor, room], by omega, by omega⟩
  | collect full tail ih =>
    exact ⟨by simpa only [collectFor, ite_eq_right full] using ih.1,
      by omega, by omega⟩

theorem collection_fuel (s : State) :
    s.neighbors.length + s.arp.length + s.destinations.length ≤ workReserve s := by
  have scaled : s.neighbors.length + s.delayed.length ≤
      (s.neighbors.length + s.delayed.length) * (s.config.queueCapacity + 1) := by
    have := Nat.mul_le_mul_left (s.neighbors.length + s.delayed.length)
      (show 1 ≤ s.config.queueCapacity + 1 by omega)
    simpa using this
  unfold workReserve
  omega

/-- From a real initialized execution, collection recomputes the attempted
action at most workCapacity times and makes no more collector calls. The
final effects evaluation is one additional raw action. This applies to
arbitrary semantic actions, with no wire-validity premise. -/
theorem reachable_collection_work {start s : State} {actions : List Action}
    {observations : List (Option Output)} (initial : Initial start)
    (run : Run start actions observations s) (a : Action) (c : Choices) :
    ∃ evaluations collections,
      CollectionEval a c (s.neighbors.length + s.arp.length + s.destinations.length)
        s (collectFor (s.neighbors.length + s.arp.length + s.destinations.length) s a c)
        evaluations collections ∧
      evaluations + 1 ≤ s.config.workCapacity + 1 ∧ collections ≤ evaluations := by
  obtain ⟨evaluations, collections, eval, bound, fewer⟩ := collection_eval_total a c
    (s.neighbors.length + s.arp.length + s.destinations.length) s
  have resource := (LinkCapacity.reachable_resources initial run).1
  have fuel := collection_fuel s
  exact ⟨evaluations, collections, eval, by omega, fewer⟩

#print axioms reachable_collection_work

/-- List-cell visits by the two reversals in the actual RA option batch.
Front insertion itself does not traverse the accumulated output. This
measure excludes address-assignment cancellation filters and table work. -/
def raReversalWork (s : State) (options : List NdOption)
    (authenticated multicastRa : Bool) (c : Choices) : Nat :=
  s.out.length + (options.foldl
    (fun acc o => raOption acc o authenticated multicastRa c true) (reverseOut s)).out.length

theorem ra_reversal_work (s : State) (options : List NdOption)
    (authenticated multicastRa : Bool) (c : Choices) :
    raReversalWork s options authenticated multicastRa c ≤
      2 * s.out.length + 4 * options.length := by
  have bound := LinkTimerCapacity.fold_out
    (fun acc o => raOption acc o authenticated multicastRa c) options s 4
    (fun acc o => LinkReceiveCapacity.raOption_out acc o authenticated multicastRa c)
  have same := congrArg (fun state : State => state.out.length)
    (raOptions_eq_fold s options authenticated multicastRa c)
  simp only [raOptions, reverseOut, List.length_reverse] at same
  unfold raReversalWork reverseOut
  rw [same]
  omega

#print axioms ra_reversal_work

end LinkWork
