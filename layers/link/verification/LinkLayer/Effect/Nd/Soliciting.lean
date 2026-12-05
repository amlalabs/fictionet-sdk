import FictionetLayerLink
import LinkLayer.Effect.Nd.NoActions

/-! # `nd::soliciting`, the one place proofs read it

`soliciting(solicit)` is `NO_ACTIONS` with the solicitation `solicit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Straight-line effect of `nd::soliciting`. -/
theorem soliciting_eq (solicit : nd.Solicit) :
    nd.soliciting solicit = ok { nd.NO_ACTIONS with solicit } := by
  simp only [nd.soliciting, no_actions_eq]

end LinkEffect
