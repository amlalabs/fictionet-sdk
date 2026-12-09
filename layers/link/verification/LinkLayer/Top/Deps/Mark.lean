import LinkLayer.Inv.State.Mark
import LinkLayer.Top.Deps.Macros

/-! # `TopRel` with the deferral mark set or cleared

Only `StateInv.deferred_le` reads the mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

theorem TopRel.mark {c : _root_.Link.Calls.Config} {s : ArrayLink} {l h} (hrel : TopRel c s l h)
    (d : When) (hd : ∀ t : U64, d = .At t → t.val ≤ s.now.val) :
    TopRel c { s with deferred := d } l h := by
  obtain ⟨q, body⟩ := hrel
  refine ⟨q, ?_⟩
  exact
    { runs := body.runs
      kept := body.kept
      inv := LinkLayerState.StateInv.mark body.inv d hd
      solicit_at := body.solicit_at
      cap_fresh := body.cap_fresh }

end LinkLayerTop
