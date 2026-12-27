module

public import FictionetLayerTcp
public import Library
import all FictionetLayerTcp.Groups.seq_max64

/-! # `seq::max64`, the one place proofs read it

`max64` answers the larger of two times (`greater`). `max64_eq` is the only
proof that unfolds `seq.max64`; `greater_val` is the answer as a number.
`max64_val` reads that number off a run, and `max64_exists` gives the run
with its number.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The larger of `a` and `b`. -/
def greater (a b : U64) : U64 := if a < b then b else a

/-- The effect lemma of `seq::max64`. -/
theorem max64_eq (a b : U64) : seq.max64 a b = ok (greater a b) := by
  unfold seq.max64 greater; split <;> rfl

theorem greater_val (a b : U64) : (greater a b).val = max a.val b.val := by
  unfold greater
  split
  · rename_i h; have : a.val < b.val := h; omega
  · rename_i h; have : ¬ a.val < b.val := h; omega

/-- A run of `max64` answers the larger value. -/
theorem max64_val {a b c : U64} (run : seq.max64 a b = ok c) : c.val = max a.val b.val := by
  rw [max64_eq] at run
  rw [← Library.ok_inj run]
  exact greater_val a b

/-- `max64` always answers, with the larger value. -/
theorem max64_exists (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val :=
  ⟨greater a b, max64_eq a b, greater_val a b⟩

end TcpEffect

end
