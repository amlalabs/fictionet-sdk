import FictionetLayerLink

/-! # `elapsed`, the one place proofs read it

`elapsed now since duration` answers whether `duration` has passed since
`since` at `now`. `elapsed_spec` states it; this is the only file that
unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

theorem elapsed_spec (now since duration : U64) :
    elapsed now since duration = ok (decide (since.val + duration.val ≤ now.val)) := by
  unfold elapsed
  simp only [lift, bind_ok, ← Bool.decide_and, ge_iff_le, UScalar.le_equiv, core.num.U64.wrapping_sub_val_eq]
  congr 2
  scalar_tac

end LinkLayerState
