module

public import EntropySpec.Runs
public import EntropySatisfiable

@[expose] public section

/-! Closed corollaries for the concrete stream model. Bounds on `view` of an
arbitrary implementation do not bound its hidden storage. This model stores
only the seed and position; the generator is trusted configuration. -/

namespace EntropySpec.Satisfiable

/-- All state fields of the concrete stream are bounded, over every run of
the API. A position at the end of the keystream needs 71 bits, not 70. -/
theorem stream_memory (G : Generator) (state : Stream)
    (reachable : (streamModel G).Reaches state) :
    state.seed.bytes.length = 32 ∧ state.pos < 2 ^ 71 := by
  have bound := (stream_obligations G).reaches_within reachable
  change state.pos ≤ keystreamLength at bound
  exact ⟨state.seed.length_eq, Nat.lt_of_le_of_lt bound (by decide)⟩

/-- The concrete API's states refine the stream transition system without
assuming an unproved implementation contract. -/
theorem stream_refines (G : Generator) (state : Stream)
    (reachable : (streamModel G).Reaches state) :
    ∃ root, Reachable G root state :=
  (stream_obligations G).reaches_spec reachable

/-- Fixed draws have a legal result while their bytes fit. The separate
sampler progress condition is not hidden in this theorem. -/
theorem stream_fill_progress (G : Generator) (state : Stream) (length : Nat)
    (fits : state.pos + length ≤ keystreamLength) :
    (streamModel G).fill state length = some (fill G state length) := by
  change (if state.pos + length ≤ keystreamLength then some (fill G state length) else none) = _
  rw [ite_eq_left fits]

/-- Exhaustion is explicit in the model; callers must handle this outcome. -/
theorem stream_fill_exhausted (G : Generator) (state : Stream) (length : Nat)
    (exhausted : keystreamLength < state.pos + length) :
    (streamModel G).fill state length = none := by
  change (if state.pos + length ≤ keystreamLength then some (fill G state length) else none) = _
  rw [ite_eq_right (by omega)]
  rfl

#print axioms stream_memory
#print axioms stream_refines
#print axioms stream_fill_progress
#print axioms stream_fill_exhausted

end EntropySpec.Satisfiable
