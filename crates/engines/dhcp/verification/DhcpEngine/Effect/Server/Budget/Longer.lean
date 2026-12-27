import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::longer`, the one place proofs read it

`longer a b`: the larger of two lengths.

Form: straight-line (one outcome). `longer_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::longer`. -/
theorem longer_eq (a b : Usize) :
    server.budget.longer a b = ok (if a.val > b.val then a else b) := by
  unfold server.budget.longer
  by_cases h : a > b
  · have h' : a.val > b.val := h
    simp [h, h']
  · have h' : ¬ a.val > b.val := h
    simp [h, h']

theorem longer_val (a b : Usize) : (if a.val > b.val then a else b).val = max a.val b.val := by
  split <;> omega

end DhcpServerBudget
