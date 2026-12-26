import FictionetLayerLink.Groups.when_is

/-! # `when_is`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

theorem when_is_spec (w : When) (now : U64) :
    when_is w now = ok (match w with | .Never => false | .At t => decide (t = now)) := by
  cases w <;> rfl

end LinkLayerState
