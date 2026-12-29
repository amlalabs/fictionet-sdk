import LinkLayer.Step.NoHangs.Ends
import LinkLayer.Lemmas.NoHangs.Defs
import CoreProofs.Lemmas.NoHangs

/-! # Every move from an `NhGround` link lowers its work

`ground_step_lowers`: a `Step` from an `NhGround` link to one with at most `most`
notices left to pull lowers `work most now`, one case per kind of move
(`Ends.lean`); a pull never answers `Taken`
(`LinkLayerTop.pull_ne_taken`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **Every `Step` from an `NhGround` link lowers the work.** -/
theorem ground_step_lowers {s s' : lm.State} {now : U64} {sent : Bool} {most : Nat}
    (g : NhGround s) (few : LinkDriven.pullsLeft now s' ≤ most) (st : Step lm.takes now s sent s') :
    work most now s' < work most now s := by
  obtain ⟨c, q, inv, hsol, -⟩ := g
  cases st with
  | taken e => exact (LinkLayerTop.pull_ne_taken _ _ _ e).elim
  | up e => exact up_lowers inv e
  | emit e len w => exact emit_lowers inv hsol few e len w
  | unsent e u => exact unsent_lowers inv hsol few e u
  | deferred e d => exact deferred_lowers inv hsol few e d

#print axioms ground_step_lowers

end LinkNoHangs
