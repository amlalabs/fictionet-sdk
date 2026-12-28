import StackProofs.Top.Glue.PollUdpColdWildcardManyState

/-! # A native head drop on a row with queued cold UDP wildcards

A pull that finds the report slot empty takes the first entry off a row whose IPv6
lookup failed, one per call, and never from inside the row's native FIFO.
`ColdWildcardDropAt` is that drop read off the native rows: the entry, its report,
and the trackers left, each moved down by the drops on its own row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard tracked at index `k` of row `i`. -/
def coldWildcardOccAt (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    Option ColdWildcardOccurrence :=
  (tracked.find? fun t => decide (t.occ.slot = i ∧ t.pos = k)).map (·.occ)

/-- The trackers after `gone i` entries left the front of each row `i`. -/
def coldWildcardAfterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked) :
    List ColdWildcardTracked :=
  tracked.filterMap fun t =>
    if t.pos < gone t.occ.slot then none else some { t with pos := t.pos - gone t.occ.slot }

section ColdWildcardManyDrops

/-! ## Trackers -/

theorem coldWildcardAfterDrops_zero (tracked : List ColdWildcardTracked) :
    coldWildcardAfterDrops (fun _ => 0) tracked = tracked := by
  simp [coldWildcardAfterDrops]

theorem coldWildcardAfterDrops_add (gone later : Usize → Nat) (tracked : List ColdWildcardTracked) :
    coldWildcardAfterDrops later (coldWildcardAfterDrops gone tracked) =
      coldWildcardAfterDrops (fun i => gone i + later i) tracked := by
  unfold coldWildcardAfterDrops
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  by_cases h : t.pos < gone t.occ.slot
  · simp [h, Nat.lt_add_right (later t.occ.slot) h]
  · simp only [h, ↓reduceIte, Option.bind_some, Nat.sub_sub]
    congr 1
    exact propext (by omega)

/-! ## Rows -/

/-- A queue has one view. -/
theorem coldWildcard_view_unique {M Q : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef Q (Slice U8)} {q : Queue M Q} {es es' : List Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (v : View refM refP q es met pay) (v' : View refM refP q es' met' pay') :
    es' = es ∧ met' = met ∧ pay' = pay := by
  obtain rfl := Library.ok_inj (v'.hmeta.symm.trans v.hmeta)
  obtain rfl := Library.ok_inj (v'.hpay.symm.trans v.hpay)
  have hLen : es'.length = es.length := v'.len.symm.trans v.len
  exact ⟨List.ext_getElem hLen fun k h₁ h₂ =>
    Option.some.inj ((v'.slots k h₁).symm.trans (v.slots k h₂)), rfl, rfl⟩

end ColdWildcardManyDrops

end StackGlue.Poll
