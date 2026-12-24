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

/-- One entry native code dropped from the front of row `slot`. `occ` is the
tracked wildcard it was, or none for an ordinary packet; `report` is what the
pull that empties the `send_error` slot answers for it. -/
structure ColdWildcardManyDrop where
  slot : Usize
  entry : Meta
  occ : Option ColdWildcardOccurrence
  report : Ab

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

variable {UM U P Rows Addr : Type}
private abbrev uRowsDrops (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- One native head drop. Only an ordinary packet waits for a lookup here, so no
tracked wildcard leaves. -/
structure ColdWildcardDropAt (mem : memory.Memory UM U P Rows Addr)
    (rows : Rows) (tracked : List ColdWildcardTracked) (d : ColdWildcardManyDrop)
    (rows' : Rows) (tracked' : List ColdWildcardTracked) : Prop where
  /-- The row loses exactly its first entry; the metadata and octets stay where they were. -/
  head : ∃ sock tx' es met pay, (uRowsDrops mem).row rows d.slot = ok (some sock) ∧
    (uRowsDrops mem).row rows' d.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    sock.wait_v6 = .Failed ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay
  other : ∀ j, j ≠ d.slot → (uRowsDrops mem).row rows' j = (uRowsDrops mem).row rows j
  count : (uRowsDrops mem).count rows' = (uRowsDrops mem).count rows
  occ : d.occ = coldWildcardOccAt tracked d.slot 0
  trackers : tracked' = coldWildcardAfterDrops (fun j => if j = d.slot then 1 else 0) tracked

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

/-- A tracker left is an old one, moved down by the entries gone from its row. -/
theorem mem_coldWildcardAfterDrops {gone : Usize → Nat} {tracked : List ColdWildcardTracked}
    {t : ColdWildcardTracked} :
    t ∈ coldWildcardAfterDrops gone tracked ↔
      { t with pos := t.pos + gone t.occ.slot } ∈ tracked := by
  unfold coldWildcardAfterDrops
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨old, hMem, hEq⟩
    split at hEq
    · cases hEq
    · rename_i hLe
      obtain rfl := Option.some.inj hEq
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hLe)] using hMem
  · intro hMem
    exact ⟨_, hMem, by simp⟩

theorem coldWildcardOccAt_afterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) :
    coldWildcardOccAt (coldWildcardAfterDrops gone tracked) i k =
      coldWildcardOccAt tracked i (gone i + k) := by
  unfold coldWildcardOccAt coldWildcardAfterDrops
  induction tracked with
  | nil => rfl
  | cons t rest ih =>
    rw [List.filterMap_cons, List.find?_cons]
    by_cases hSlot : t.occ.slot = i
    · by_cases hPos : t.pos = gone i + k
      · simp [hSlot, hPos]
      · by_cases hGone : t.pos < gone i
        · simpa [hSlot, hPos, hGone] using ih
        · have : t.pos - gone i ≠ k := by omega
          simpa [hSlot, hPos, hGone, List.find?_cons, this] using ih
    · by_cases hGone : t.pos < gone t.occ.slot
      · simpa [hSlot, hGone] using ih
      · simpa [hSlot, hGone, List.find?_cons] using ih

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

#print axioms coldWildcardOccAt_afterDrops

end StackGlue.Poll
