import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkWakeLate
import LinkLayer.Top.Called.NeverDeferred

/-! # At rest, no timer of Neighbor Discovery is late

The arm `Late.link` of the whole-stack statement with no frame refused, in a stack that stood between two calls: Link
asks to be woken by then (`link_wake_late`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat}

theorem link_not_late_at_rest (stood : Stood o s n state m g r) (rest : AtRest state t)
    (late : LinkNow s r fun q => NdLate s False q t) : False := by
  obtain ⟨q, runs, late⟩ := late
  have reached := stood.with_.reached
  obtain ⟨w, run, early⟩ := link_wake_late reached stood.starts stood.link.noAnycast stood.link.called.never_deferred
    stood.with_.holds.link stood.with_.records.linkLog
  obtain ⟨link, _, linkRun, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
  obtain rfl := Library.ok_inj (run.symm.trans linkRun)
  have bound := early q runs t late
  omega

end StackAccept
