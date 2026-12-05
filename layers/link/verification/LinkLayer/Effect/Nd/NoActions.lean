import FictionetLayerLink

/-! # `nd::NO_ACTIONS`, the one place proofs read it

The actions of a step that asks for nothing: keep the default routers,
solicit nothing, keep the queued packets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- `nd::NO_ACTIONS` field by field. -/
theorem no_actions_eq :
    nd.NO_ACTIONS = { routers := .Keep, solicit := .Nothing, queued := .Keep } := by
  simp only [nd.NO_ACTIONS]

end LinkEffect
