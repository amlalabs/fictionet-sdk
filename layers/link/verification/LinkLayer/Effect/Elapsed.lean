import FictionetLayerLink
import Library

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
  simp only [lift, bind_ok]
  have hsub := Library.u64_saturating_sub_val now since
  by_cases h1 : now ≥ since
  · have h1' : since.val ≤ now.val := by scalar_tac
    by_cases h2 : core.num.U64.saturating_sub now since ≥ duration
    · have h2' : duration.val ≤ now.val - since.val := by
        have : duration.val ≤ (core.num.U64.saturating_sub now since).val := by scalar_tac
        omega
      simp [h1, h2, show since.val + duration.val ≤ now.val by omega]
    · have h2' : ¬ duration.val ≤ now.val - since.val := by
        intro hc; apply h2; scalar_tac
      simp [h1, h2, show ¬ since.val + duration.val ≤ now.val by omega]
  · have h1' : ¬ since.val ≤ now.val := by intro hc; apply h1; scalar_tac
    simp [h1, show ¬ since.val + duration.val ≤ now.val by omega]

end LinkLayerState
