module

public import FictionetLayerTcp
public import Library
import all FictionetLayerTcp.Groups.seq_min64

/-! # `seq::min64`, the one place proofs read it

`min64` answers the smaller of two times (`lesser`). `min64_eq` is the only
proof that unfolds `seq.min64`; `lesser_val` is the answer as a number.
`min64_val` reads that number off a run, `min64_exists` gives the run with
its number, and `min64_le_left` and `min64_of_le` are the two bounds proofs
use.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The smaller of `a` and `b`. -/
def lesser (a b : U64) : U64 := if a < b then a else b

/-- The effect lemma of `seq::min64`. -/
theorem min64_eq (a b : U64) : seq.min64 a b = ok (lesser a b) := by
  unfold seq.min64 lesser; split <;> rfl

theorem lesser_val (a b : U64) : (lesser a b).val = min a.val b.val := by
  unfold lesser
  split
  · rename_i h; have : a.val < b.val := h; omega
  · rename_i h; have : ¬ a.val < b.val := h; omega

/-- A run of `min64` answers the smaller value. -/
theorem min64_val {a b c : U64} (run : seq.min64 a b = ok c) : c.val = min a.val b.val := by
  rw [min64_eq] at run
  rw [← Library.ok_inj run]
  exact lesser_val a b

/-- `min64` always answers, with the smaller value. -/
theorem min64_exists (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  ⟨lesser a b, min64_eq a b, lesser_val a b⟩

/-- A run of `min64` answers at most its first argument. -/
theorem min64_le_left {a b c : U64} (run : seq.min64 a b = ok c) : c.val ≤ a.val := by
  have := min64_val run; omega

/-- `min64` of a value no larger than the other answers it. -/
theorem min64_of_le (a b : U64) (le : a ≤ b) : seq.min64 a b = ok a := by
  rw [min64_eq]
  congr 1
  apply UScalar.eq_of_val_eq
  have : a.val ≤ b.val := le
  rw [lesser_val]; omega

end TcpEffect

end
