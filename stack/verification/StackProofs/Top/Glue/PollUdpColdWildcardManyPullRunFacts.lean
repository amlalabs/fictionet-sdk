import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunTrace

/-! # What a run of `Udp.pull` adds up to

Read off the trace: the ordinary history and the wildcard log gain exactly the
answers of their own sends, in order, and every tracked wildcard either is still
queued or gave one refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- What the answers `obs` of a run from `a` to `b` add up to. -/
structure ColdWildcardManyPullTotals (a b : ColdWildcardManyAt UM U P Rows Addr)
    (obs : List (layer.Pulled Ab × ColdWildcardPullSource)) : Prop where
  /-- The run goes on from `a.l`. -/
  events : ∃ el, b.l = a.l ++ el
  history : b.h = a.h ++ obs.flatMap fun o => o.2.ordinaryItems o.1
  log : b.wcLog = a.wcLog ++ obs.flatMap fun o => o.2.logItems
  answers : ∀ o ∈ obs, o.2.Answers o.1
  /-- Equal sends count as often as they were queued. -/
  wildcards : (a.tracked.map (·.occ)).Perm
    (obs.filterMap (fun o => o.2.leaves) ++ b.tracked.map (·.occ))
  /-- The wildcards still queued keep their order. -/
  order : (b.tracked.map (·.occ)).Sublist (a.tracked.map (·.occ))
  /-- The refusal owed at the start is reported by the first pull, once. -/
  owed : obs.filterMap (fun o => match o.2 with | .unsent occ why => some (occ, why) | _ => none) =
    if obs = [] then [] else a.refusal.toList

@[simp] theorem ColdWildcardTracked.settled_occ (t : ColdWildcardTracked) : t.settled.occ = t.occ := rfl

@[simp] theorem ColdWildcardTracked.afterHead_occ (c : Cfg) (i : Usize) (t : ColdWildcardTracked) :
    (t.afterHead c i).occ = t.occ := by
  unfold ColdWildcardTracked.afterHead; split <;> rfl

end StackGlue.Poll
