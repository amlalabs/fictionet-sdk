import LinkLayer.Effect.Elapsed

/-! # `when_elapsed`, the one place proofs read it

`when_elapsed w now duration` answers whether `duration` has passed since
`w` at `now`, true for `Never`. `when_elapsed_spec` states it; this is the
only file that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

theorem when_elapsed_spec (w : When) (now duration : U64) :
    when_elapsed w now duration =
      ok (match w with | .Never => true | .At t => decide (t.val + duration.val ≤ now.val)) := by
  cases w with
  | Never => rfl
  | At t => unfold when_elapsed; exact elapsed_spec now t duration

end LinkLayerState
