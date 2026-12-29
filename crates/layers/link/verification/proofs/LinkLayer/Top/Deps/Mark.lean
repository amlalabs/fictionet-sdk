import LinkLayer.Inv.State.Mark
import LinkLayer.Top.Deps.Clock

/-! # `TopRel` with the deferral mark set or cleared

Only `StateInv.deferred_le` reads the mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem TopRel.mark {c : _root_.Link.Calls.Config} {s : lm.State} {l h} (hrel : TopRel c s l h)
    (d : When) (hd : ∀ t : U64, d = .At t → t.val ≤ s.now.val)
    (hl : ∀ t : U64, d = .At t → s.last_deferral = .At t) :
    TopRel c { s with deferred := d } l h := by
  obtain ⟨q, body⟩ := hrel
  refine ⟨q, ?_⟩
  exact { body with inv := LinkLayerState.StateInv.mark body.inv d hd hl }

end LinkLayerTop
