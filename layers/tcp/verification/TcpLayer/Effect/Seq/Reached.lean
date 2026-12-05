import FictionetLayerTcp

/-! # `seq::reached`, the one place proofs read it

A deadline `a` is reached at `now` when it is set (below `FAR`) and not
after `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val ≤ now.val ∧ a.val < seq.FAR.val)) := by
  unfold seq.reached
  by_cases h1 : a.val ≤ now.val <;> by_cases h2 : a.val < seq.FAR.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

end TcpLayerTier1
