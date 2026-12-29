import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant

/-! # The deferral mark through `StateInv`'s frame

Only `deferred_le` reads the mark: setting it at a time the link has reached,
or clearing it, keeps `StateInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

theorem StateInv.mark {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (d : When) (hd : ∀ t : U64, d = .At t → t.val ≤ s.now.val)
    (hl : ∀ t : U64, d = .At t → s.last_deferral = .At t) :
    StateInv c { s with deferred := d } q :=
  LinkStateFrame.inv_frame inv [.deferred] []
    (by frame_same)
    (by frame_same)
    (by
      state_frame_rest
      case deferredLe => exact hd
      case deferredLast => exact hl)

end LinkLayerState
