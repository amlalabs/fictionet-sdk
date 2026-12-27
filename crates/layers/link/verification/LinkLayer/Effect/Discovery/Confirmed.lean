import FictionetLayerLink

/-! # `discovery::Confirmed` read as `Bool`

`readConfirmed` is the one reading of the native `Confirmed` flag; the
effect lemma of `apply6` and the ND proofs both use it. -/

open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerNdCore

/-- Read `discovery.Confirmed` to `Bool`. -/
def readConfirmed : discovery.Confirmed → Bool
  | .No => false
  | .Yes => true

end LinkLayerNdCore
