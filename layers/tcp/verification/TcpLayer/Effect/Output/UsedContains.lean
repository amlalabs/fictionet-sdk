import FictionetLayerTcp.Groups.output_used_contains
import Library

/-! # `output::used_contains`, the one place proofs read it

`used_contains` checks whether `idx` appears among the first `out` entries of
the 4-element `used` array.

`used_contains_eq` states this equation directly as `usedContainsValue`. This
is the only file that unfolds `output.used_contains`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The Boolean `used_contains` answers for `used`, `out`, and `idx`. -/
def usedContainsValue (used : Std.Array Usize 4#usize) (out idx : Usize) : Bool :=
  ((((decide (out > 0#usize) && decide (used.val[0]'(by have := used.property; simp only [UScalar.ofNatCore_val_eq] at this; omega) = idx)) ||
    (decide (out > 1#usize) && decide (used.val[1]'(by have := used.property; simp only [UScalar.ofNatCore_val_eq] at this; omega) = idx))) ||
    (decide (out > 2#usize) && decide (used.val[2]'(by have := used.property; simp only [UScalar.ofNatCore_val_eq] at this; omega) = idx))) ||
    (decide (out > 3#usize) && decide (used.val[3]'(by have := used.property; simp only [UScalar.ofNatCore_val_eq] at this; omega) = idx)))

/-- The effect lemma of `used_contains`, the only proof that unfolds it. -/
theorem used_contains_eq (used : Std.Array Usize 4#usize) (out idx : Usize) :
    output.used_contains used out idx = ok (usedContainsValue used out idx) := by
  unfold output.used_contains usedContainsValue
  obtain ⟨i0, hi0, hv0⟩ := Library.ok_of_spec (Std.Array.index_usize_spec used 0#usize (by simp))
  obtain ⟨i1, hi1, hv1⟩ := Library.ok_of_spec (Std.Array.index_usize_spec used 1#usize (by simp))
  obtain ⟨i2, hi2, hv2⟩ := Library.ok_of_spec (Std.Array.index_usize_spec used 2#usize (by simp))
  obtain ⟨i3, hi3, hv3⟩ := Library.ok_of_spec (Std.Array.index_usize_spec used 3#usize (by simp))
  rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok]
  simp only [hv0, hv1, hv2, hv3, UScalar.ofNatCore_val_eq]

end TcpEffect
