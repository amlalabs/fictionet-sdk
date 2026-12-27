import Aeneas

/-! # Raising an edge to `ack + window` -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpEffect

/-- The larger of `edge` and `ack + window`, which stops at the last number. -/
theorem raise_val (edge ack window : U64) :
    (if core.num.U64.saturating_add ack window > edge then core.num.U64.saturating_add ack window
      else edge).val = max edge.val (min U64.max (ack.val + window.val)) := by
  have sum := core.num.U64.saturating_add_val_eq ack window
  split <;> rename_i order <;> rw [gt_iff_lt, UScalar.lt_equiv, sum] at order <;>
    simp only [sum, UScalar.max_UScalarTy_U64_eq] at order ⊢ <;> omega

end TcpEffect
