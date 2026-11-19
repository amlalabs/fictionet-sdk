import TcpEngineRefines.View.Tcb

/-! # Deadlines (`control::later`)

Every deadline the engine sets is `later(at, duration)`: `at + duration`,
or `FAR` (2^63) when that is later. The spec's deadline is `at + duration`
with no bound; `stored` relates the two (`min · far`). Below `FAR` the sum
is exact, so `later` computes the spec's deadline as stored.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

theorem far_spec : control.FAR ⦃ f => f.val = far ⦄ := by
  unfold control.FAR
  step* by scalar_tac
  all_goals simp_all [far, U64.size, U64.numBits]

/-- `later at duration` is `at + duration` capped at `FAR`. -/
theorem later_spec (at' duration : U64) :
    ∃ r, control.later at' duration = ok r ∧ r.val = min (at'.val + duration.val) far := by
  obtain ⟨f, hf, hfv⟩ := TableProofs.ok_of_spec far_spec
  have f63 : far = 2 ^ 63 := rfl
  unfold control.later
  rw [hf, bind_ok]
  by_cases h1 : at' ≥ f
  · have : f.val ≤ at'.val := h1
    simp only [h1, ↓reduceIte]
    exact ⟨_, rfl, by omega⟩
  · have hlt : at'.val < f.val := by have : ¬ f.val ≤ at'.val := h1; omega
    simp only [h1, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := f) (y := at') (by omega))
    rw [hi1, bind_ok]
    by_cases h2 : duration ≥ i1
    · have : i1.val ≤ duration.val := h2
      simp only [h2, ↓reduceIte]
      exact ⟨_, rfl, by omega⟩
    · have : duration.val < i1.val := by have : ¬ i1.val ≤ duration.val := h2; omega
      simp only [h2, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := at') (y := duration) (by have := f.hBounds; scalar_tac))
      exact ⟨r, hr, by omega⟩

/-- A deadline `later` computes is the spec's, as stored. -/
theorem later_stored (at' duration : U64) :
    ∃ r, control.later at' duration = ok r ∧ stored (some r) (some (at'.val + duration.val)) := by
  obtain ⟨r, hr, hv⟩ := later_spec at' duration
  exact ⟨r, hr, by simp [stored, hv]⟩

#print axioms later_spec

end TcpEngineRefines
