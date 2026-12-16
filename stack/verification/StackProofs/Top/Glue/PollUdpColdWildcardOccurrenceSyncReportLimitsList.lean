import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsCheck

/-! # The wildcard reports of a list of drops

Each dropped wildcard has one report and one removed index, in the same order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reports that are for a wildcard, in order, each with that wildcard. -/
def coldWildcardOwnReports (reports : List (Ab × Option ColdWildcardOccurrence)) :
    List (Ab × ColdWildcardOccurrence) :=
  reports.filterMap fun r => r.2.map (r.1, ·)

/-- One `DoesNotFit` for each removed index, in the order of `removed`. -/
def coldWildcardSizeReports (tracked : List ColdWildcardTracked) (removed : List ColdWildcardSyncRemoval) :
    List (Ab × ColdWildcardOccurrence) :=
  removed.filterMap fun r => (tracked[r.index]?).map (.Sent (.Refused .DoesNotFit), ·.occ)

theorem coldWildcardOwnReports_drops {tracked : List ColdWildcardTracked} {drain : ColdWildcardSyncDrain}
    {earlier drops : List ColdWildcardManyDrop}
    (owner : ∀ k d, drops[k]? = some d →
      d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) ∧
        (d.occ ≠ none → d.report = .Sent (.Refused .DoesNotFit))) :
    coldWildcardOwnReports (coldWildcardDropReports drops) =
      coldWildcardSizeReports tracked (coldWildcardRemovedBy tracked drain earlier drops) := by
  unfold coldWildcardOwnReports coldWildcardSizeReports coldWildcardRemovedBy coldWildcardDropReports
  conv_lhs => rw [← List.zipIdx_map_fst 0 drops]
  rw [List.filterMap_map, List.filterMap_map, List.filterMap_filterMap]
  refine List.filterMap_congr fun e he => ?_
  obtain ⟨occ, report⟩ := owner e.2 e.1 (List.mem_zipIdx_iff_getElem?.mp he)
  rw [coldWildcardOccAt_eq_index] at occ
  simp only [Function.comp_apply]
  cases found : coldWildcardIndexAt tracked e.1.slot
      (coldWildcardGone (earlier ++ drops.take e.2) e.1.slot) with
  | none => rw [found] at occ; simp [occ]
  | some j =>
    obtain ⟨t, at_, _⟩ := coldWildcardIndexAt_some found
    rw [found] at occ
    have occ : e.1.occ = some t.occ := by simpa [at_] using occ
    simp [occ, at_, report (by rw [occ]; simp)]

section ColdWildcardDropOwners

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsLl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The wildcard a drop took, by its place before all drops, and its report. -/
theorem ColdWildcardDrops.owner_at {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked after : List ColdWildcardTracked}
    {earlier drops : List ColdWildcardManyDrop} {k : Nat} {d : ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows (coldWildcardAfterDrops (coldWildcardGone earlier) tracked)
      (drops.take (k + 1)) rows' after) (here : drops[k]? = some d) :
    d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) ∧
      (d.occ ≠ none → d.report = .Sent (.Refused .DoesNotFit)) := by
  have last : (drops.take (k + 1))[k]? = some d := by rw [List.getElem?_take_of_lt (by omega), here]
  obtain ⟨_, before, _, _, taken, one⟩ := gone.at_rank last
  rw [List.take_take, Nat.min_eq_left (by omega)] at taken
  refine ⟨?_, fun wild => ?_⟩
  · rw [one.occ, taken.tracked_eq, coldWildcardAfterDrops_add, coldWildcardOccAt_afterDrops,
      Nat.add_zero, coldWildcardGone_append]
    rfl
  · obtain ⟨_, _, _, _, _, _, _, cause, _⟩ := one.head
    cases cause with
    | unfit _ _ report => exact report
    | unresolved _ ordinary _ => exact (wild ordinary).elim

/-- A row readable after some drops was readable before them. -/
theorem ColdWildcardDrops.start_of_end {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize}
    {sock' : Socket U P} {es' : List Meta} {met' : Slice Meta} {pay' : Slice U8}
    (read : (uRowsLl mem).row rows' i = ok (some sock'))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay') :
    ∃ sock es met pay, (uRowsLl mem).row rows i = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay := by
  by_cases quiet : coldWildcardDropsAt drops i = []
  · exact ⟨sock', es', met', pay', (gone.table.2 i quiet).symm.trans read, view⟩
  · obtain ⟨d, at_⟩ := List.exists_mem_of_ne_nil _ quiet
    obtain ⟨here, slot⟩ := List.mem_filter.mp at_
    obtain rfl := of_decide_eq_true slot
    exact gone.start_row here

theorem udp_set_sizes_sizes {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLl mem))
    {u v : UdpState} {z4 z6 : Usize} (run : Udp.set_sizes mem u z4 z6 = ok v) :
    v.size4_max = z4 ∧ v.size6_max = z6 := by
  unfold Udp.set_sizes at run
  dsimp only at run
  split at run
  · exact udp_drop_unfit_sizes rows run
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl⟩

/-- The native drain is a function of the state it starts at. -/
theorem UdpSendErrorDrain.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    (one : UdpSendErrorDrain mem now u v) (two : UdpSendErrorDrain mem now u v') : v = v' := by
  induction one with
  | done free => cases two with
    | done => rfl
    | step owed => rw [free] at owed; cases owed
  | step owed once _ ih => cases two with
    | done free => rw [free] at owed; cases owed
    | step _ once' rest' =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (once.symm.trans once')
      exact ih rest'

end ColdWildcardDropOwners

#print axioms coldWildcardOwnReports_drops
#print axioms ColdWildcardDrops.owner_at

end StackGlue.Poll
