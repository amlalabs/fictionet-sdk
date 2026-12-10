import LinkLayer.Step.NoHangs.Ends
import LinkLayer.Lemmas.NoHangs.Defs
import CoreProofs.Lemmas.NoHangs

/-! # Every move from an `NhGround` link lowers its work

`ground_step_lowers`: a `Step` from an `NhGround` link to one whose
owed-up ring holds at most 32 lowers `work now`, one case per kind of move
(`Ends.lean`); a pull never answers `Taken`
(`LinkLayerTop.pull_ne_taken`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

/-- **Every `Step` from an `NhGround` link lowers the work.** -/
theorem ground_step_lowers {s s' : ArrayLink} {now : U64} {sent : Bool}
    (g : NhGround s) (up' : s'.owed_up_len.val ≤ 32) (st : Step linkTakes now s sent s') :
    work now s' < work now s := by
  obtain ⟨c, q, inv, hsol, cap⟩ := g
  cases st with
  | taken e => exact (LinkLayerTop.pull_ne_taken _ _ _ e).elim
  | up e => exact up_lowers inv cap e
  | emit e len w => exact emit_lowers inv hsol up' e len w
  | unsent e u => exact unsent_lowers inv hsol up' e u
  | deferred e d => exact deferred_lowers inv hsol up' e d

#print axioms ground_step_lowers

end LinkNoHangs
