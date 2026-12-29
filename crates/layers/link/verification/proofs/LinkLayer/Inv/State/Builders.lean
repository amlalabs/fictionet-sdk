import LinkLayer.Inv.State.FrameTactic

/-! # Builders for `StateInv`

Steps that change one native field and re-prove only the invariant fields
that read it. Each builder goes through `LinkStateFrame.inv_frame`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Setting the wake deadline `due` keeps `StateInv` once `dueBound` holds
for the new deadline. -/
theorem StateInv.with_due {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {d : U64}
    (inv : StateInv c s q) (hdb : dueBound { s with due := d }) :
    StateInv c { s with due := d } q :=
  LinkStateFrame.inv_frame inv [.due] [] (by frame_same) (by frame_same) (by
    state_frame_rest
    case dueBoundFld => exact hdb)

end LinkLayerState
