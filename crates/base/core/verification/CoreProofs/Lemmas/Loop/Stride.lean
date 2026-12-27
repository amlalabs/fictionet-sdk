module

public import Library

@[expose] public section

/-! A bounded search can stop at the current index or continue at any
strictly larger index. The same induction handles every forward stride. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- A search result follows from the result past the bound and one round
that may use results at larger indices. Fuel bounds the rounds even when
the amount skipped is determined by data read during a round. -/
theorem loopStrideSearch_eq {α : Type _} (search : Usize → Result α)
    (bound : Nat) (expected : Nat → Usize → α)
    (done : ∀ fuel index, bound ≤ index.val → search index = ok (expected fuel index))
    (step : ∀ fuel index, index.val < bound →
      (∀ next, index.val < next.val → search next = ok (expected fuel next)) →
      search index = ok (expected (fuel + 1) index)) :
    ∀ fuel index, bound - index.val ≤ fuel → search index = ok (expected fuel index) := by
  intro fuel index fits
  induction fuel generalizing index with
  | zero => exact done 0 index (by omega)
  | succ fuel ih =>
    by_cases below : index.val < bound
    · apply step fuel index below
      intro next advances
      exact ih next (by omega)
    · exact done (fuel + 1) index (by omega)

end Loop
