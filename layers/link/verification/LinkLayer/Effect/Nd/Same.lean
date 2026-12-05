import FictionetLayerLink

/-! # `nd::same`, the one place proofs read it

`same(e)` keeps the entry `e` and asks for no actions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Straight-line effect of `nd::same`. -/
theorem same_eq (e : Option nd.Entry) : nd.same e = ok (e, nd.NO_ACTIONS) := by
  unfold nd.same
  rfl

end LinkEffect
