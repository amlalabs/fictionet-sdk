module

public import FictionetLayerTcp
public import Library
import all FictionetLayerTcp.Groups.seq_sub0

/-! # `seq::sub0`, the one place proofs read it

`sub0` subtracts, stopping at zero: it answers `a` less `b`, or `0` when `b`
is larger. `sub0_eq` is the only proof that unfolds `seq.sub0`; `sub0_val`
reads the answer as a number off a run, and `sub0_exists` gives the run with
its number.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The effect lemma of `seq::sub0`. -/
theorem sub0_eq (a b : U64) : seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := by
  unfold seq.sub0; rfl

/-- A run of `sub0` answers `a - b`, stopped at zero. -/
theorem sub0_val {a b c : U64} (run : seq.sub0 a b = ok c) : c.val = a.val - b.val := by
  rw [sub0_eq] at run
  rw [← Library.ok_inj run]
  exact Library.u64_saturating_sub_val a b

/-- `sub0` always answers, with `a - b` stopped at zero. -/
theorem sub0_exists (a b : U64) : ∃ r, seq.sub0 a b = ok r ∧ r.val = a.val - b.val :=
  ⟨core.num.U64.saturating_sub a b, sub0_eq a b, Library.u64_saturating_sub_val a b⟩

end TcpEffect

end
