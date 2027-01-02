import Library

/-! # Two loops whose steps agree -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace LinkEffect

/-- Two loops whose steps agree are equal. -/
theorem loop_congr {α β : Type} {f g : Usize → α → Result β} (count : Usize)
    (done : ∀ i a, ¬ i < count → f i a = g i a)
    (step : ∀ i i1 a, i < count → i + 1#usize = ok i1 → (∀ a, f i1 a = g i1 a) → f i a = g i a) : ∀ i a, f i a = g i a := by
  intro i a
  generalize left : count.val - i.val = k
  induction k generalizing i a with
  | zero => exact done i a (by scalar_tac)
  | succ k ih =>
    obtain ⟨i1, inc, after⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    exact step i i1 a (by scalar_tac) inc fun a => ih i1 a (by scalar_tac)

end LinkEffect
