import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue

/-! # The wildcard events of one `InterfaceOf.sync_sockets_slow`

A sync takes nothing off a queue. Its events are the source checks of the queued
wildcards, each at its index in the row's native FIFO. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The source check of the queued wildcard `t`. -/
def coldWildcardRecheckEvent (live : UdpLiveCfg) (t : ColdWildcardTracked) : ColdWildcardEvent :=
  if coldWildcardFallbackOk t.occ.family live.s4 live.s6 then .syncPromoteHeld t.occ t.pos live
  else match t.phase with
    | .unchecked => .syncStayUnchecked t.occ t.pos live
    | _ => .syncLoseFallback t.occ t.pos live

/-- The events of one whole sync, in the order of `tracked`. `live` is the
configuration the sync installs. -/
def coldWildcardSyncEvents (live : UdpLiveCfg) (tracked : List ColdWildcardTracked) :
    List ColdWildcardEvent :=
  tracked.map (coldWildcardRecheckEvent live)

/-- The wildcards after the sync: the same ones at the same indices, with the
phase the native check wrote. -/
def coldWildcardSynced (live : UdpLiveCfg) (tracked : List ColdWildcardTracked) :
    List ColdWildcardTracked :=
  tracked.map (·.rechecked live.s4 live.s6)

/-- A tracked wildcard is the one found at its row and index. -/
theorem coldWildcardOccAt_of_mem {tracked : List ColdWildcardTracked} {t : ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (ht : t ∈ tracked) : coldWildcardOccAt tracked t.occ.slot t.pos = some t.occ := by
  unfold coldWildcardOccAt
  induction tracked with
  | nil => cases ht
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ht with rfl | ht
    · simp
    · have ne : ¬ (a.occ.slot = t.occ.slot ∧ a.pos = t.pos) := fun ⟨slot, pos⟩ =>
        absurd (head t ht slot) (by omega)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih tail ht

/-- Every wildcard queued before the sync is queued after it at its own index, and
its check is one event. Two equal wildcards on one row are told apart by their
indices. -/
theorem coldWildcardSync_accounted (live : UdpLiveCfg) {tracked : List ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {t : ColdWildcardTracked} (ht : t ∈ tracked) :
    coldWildcardOccAt (coldWildcardSynced live tracked) t.occ.slot t.pos = some t.occ ∧
    t.rechecked live.s4 live.s6 ∈ coldWildcardSynced live tracked ∧
    coldWildcardRecheckEvent live t ∈ coldWildcardSyncEvents live tracked := by
  have member := List.mem_map_of_mem (f := (·.rechecked live.s4 live.s6)) ht
  exact ⟨coldWildcardOccAt_of_mem (t := t.rechecked live.s4 live.s6)
    (List.pairwise_map.mpr ordered) member, member, List.mem_map_of_mem ht⟩

#print axioms coldWildcardSync_accounted

end StackGlue.Poll
