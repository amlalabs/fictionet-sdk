import FictionetLayerLink

/-! # `nd::in_state`, the one place proofs read it

`in_state(en, reach)` is the entry `en` in state `reach`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Straight-line effect of `nd::in_state`. -/
theorem in_state_eq (en : nd.Entry) (reach : nd.Reach) :
    nd.in_state en reach = ok { en with reach } := by
  unfold nd.in_state
  rfl

end LinkEffect
