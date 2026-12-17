import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptState
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptQueued

/-! # The removed indices of a resolving sync, with their entries and reports

A head the first drain took was first on its row on entry. One the second drain
took was behind those that left its row before it, in either drain. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard reports of one drain's drops, by removed index. -/
theorem coldWildcardOwnReports_removed {tracked : List ColdWildcardTracked} {drain : ColdWildcardSyncDrain}
    {earlier drops : List ColdWildcardManyDrop}
    (owner : ∀ k d, drops[k]? = some d →
      d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) ∧
        d.report = drain.answer d.slot) :
    coldWildcardOwnReports (coldWildcardDropReports drops) =
      coldWildcardRemovedReports tracked (coldWildcardRemovedBy tracked drain earlier drops) := by
  unfold coldWildcardOwnReports coldWildcardRemovedReports coldWildcardRemovedBy coldWildcardDropReports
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
    obtain ⟨t, at_, slot, _⟩ := coldWildcardIndexAt_some found
    rw [found] at occ
    have occ : e.1.occ = some t.occ := by simpa [at_] using occ
    simp [occ, at_, report, slot]

section RemovedIndices

variable {UM U P Rows Addr : Type}
private abbrev uRowsRi (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
variable {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
variable {drops : List ColdWildcardManyDrop}

/-- Drop number `k` of the first drain is the only one of its row. -/
theorem ColdWildcardFailedDrops.owner_at
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d) :
    coldWildcardDropsAt drops d.slot = [d] ∧ coldWildcardGone (drops.take k) d.slot = 0 ∧
      d.occ = coldWildcardOccAt tracked d.slot 0 ∧
      d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6) := by
  have member := List.mem_of_getElem? here
  have mine : d ∈ coldWildcardDropsAt drops d.slot := List.mem_filter.mpr ⟨member, by simp⟩
  have one : coldWildcardDropsAt drops d.slot = [d] := by
    rcases gone.row_drops d.slot with ⟨none_, _⟩ | ⟨e, _, _, _, _, _, one, _⟩
    · rw [none_] at mine; cases mine
    · rw [one] at mine ⊢; rw [List.mem_singleton.mp mine]
  have whole : coldWildcardGone drops d.slot = 1 := by unfold coldWildcardGone; rw [one]; rfl
  have lt := coldWildcardGone_take_lt here (List.getElem?_eq_some_iff.mp here).1
  rw [List.take_length, whole] at lt
  have occs := gone.occs d.slot
  rw [one, whole] at occs
  exact ⟨one, Nat.lt_one_iff.mp lt, (List.cons.inj occs).1, (gone.reports d member).1⟩

/-- A row's old queue is the entry the first drain took off it, if any, and then
the queue it left, read from the same metadata and octets. -/
theorem ColdWildcardFailedDrops.row_before
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') {i : Usize}
    {sock' : Socket U P} {es' : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read' : (uRowsRi mem).row rows' i = ok (some sock'))
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met pay) :
    ∃ sock es, (uRowsRi mem).row rows i = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧ es = (coldWildcardDropsAt drops i).map (·.entry) ++ es' := by
  rcases gone.row_drops i with ⟨none_, same_⟩ | ⟨d, sock, tx', es, _, _, one, _, read, after, _, view, viewAfter, _⟩
  · exact ⟨sock', es', same_.symm.trans read', view', by rw [none_]; rfl⟩
  · obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read'))
    obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique viewAfter view'
    exact ⟨sock, _, read, view, by rw [one]; rfl⟩

/-- A wildcard the first drain removed, at its index. -/
theorem ColdWildcardFailedDrops.removed_entry
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    {k j : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d)
    (found : coldWildcardIndexAt tracked d.slot (coldWildcardGone (drops.take k) d.slot) = some j) :
    ∃ t hop sock es met pay check, tracked[j]? = some t ∧ t.occ.slot = d.slot ∧ t.pos = 0 ∧
      d.occ = some t.occ ∧ lookups t.occ.slot = .failed hop ∧
      (uRowsRi mem).row rows t.occ.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      es[t.pos]? = some d.entry ∧ (check = .Unchecked ∨ check = .Held) ∧
      ColdWildcardEntryMatch t.occ check pay.val d.entry := by
  obtain ⟨-, zero, owner, -⟩ := gone.owner_at here
  obtain ⟨t, at_, slot, pos⟩ := coldWildcardIndexAt_some found
  rw [zero] at pos found
  have mine : d.occ = some t.occ := by rw [owner, coldWildcardOccAt_eq_index, found]; simp [at_]
  obtain ⟨hop, lost⟩ := (gone.reports d (List.mem_of_getElem? here)).2 _ mine
  -- The drop itself, on rows where this one is as it was on entry.
  have first : ∃ sock es met pay check, (uRowsRi mem).row rows d.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (d.entry :: es) met pay ∧ (check = .Unchecked ∨ check = .Held) ∧
      ColdWildcardEntryMatch t.occ check pay.val d.entry := by
    clear owner found lost at_
    induction gone generalizing k with
    | nil => simp at here
    | cons one _ ih =>
      cases k with
      | zero =>
        obtain rfl := Option.some.inj here
        obtain ⟨sock, _, es, met, pay, read, _, _, view, _, owns⟩ := one.head
        obtain ⟨check, source, match_⟩ := owns _ mine
        exact ⟨sock, es, met, pay, check, read, view, source, match_⟩
      | succ k =>
        rw [List.take_succ_cons, coldWildcardGone_cons] at zero
        obtain ⟨sock, es, met, pay, check, read, rest⟩ := ih (k := k) (by simpa using here) (by omega)
        refine ⟨sock, es, met, pay, check, ?_, rest⟩
        rw [← one.other d.slot fun eq => by rw [ite_eq_left eq.symm] at zero; omega]
        exact read
  obtain ⟨sock, es, met, pay, check, read, view, source, match_⟩ := first
  exact ⟨t, hop, sock, _, met, pay, check, at_, slot, pos, mine, by rw [slot]; exact lost,
    by rw [slot]; exact read, view, by rw [pos]; rfl, source, match_⟩

/-- A wildcard the second drain removed, at its index, with its entry on the rows
before either drain. -/
theorem ColdWildcardFailedDrops.removed_later
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    {now : U64} {limits : Usize × Usize} {u : Udp UM U P Rows Addr} {post : List ColdWildcardManyDrop}
    (pulled : ColdWildcardDropsPulled mem now limits rows'
      (coldWildcardAfterDrops (coldWildcardGone drops) tracked) u 0 post)
    {k j : Nat} {d : ColdWildcardManyDrop} (here : post[k]? = some d)
    (found : coldWildcardIndexAt tracked d.slot (coldWildcardGone (drops ++ post.take k) d.slot) = some j) :
    ∃ t sock es met pay check, tracked[j]? = some t ∧ t.occ.slot = d.slot ∧
      t.pos = coldWildcardGone (drops ++ post.take k) d.slot ∧ d.occ = some t.occ ∧
      (uRowsRi mem).row rows t.occ.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      es[t.pos]? = some d.entry ∧ (check = .Unchecked ∨ check = .Held) ∧
      ColdWildcardEntryMatch t.occ check pay.val d.entry := by
  obtain ⟨_, _, _, _, _, _, chain, _⟩ := pulled k d here
  obtain ⟨t, at_, slot, pos⟩ := coldWildcardIndexAt_some found
  have mine : d.occ = some t.occ := by
    rw [(chain.owner_at here).1, coldWildcardOccAt_eq_index, found]; simp [at_]
  have last : (post.take (k + 1))[k]? = some d := by rw [List.getElem?_take_of_lt (by omega), here]
  obtain ⟨sock', es', met, pay, read', view'⟩ := chain.start_row (List.mem_of_getElem? last)
  obtain ⟨entry, owner, _⟩ := chain.entry_before last read' view'
  rw [List.take_take, Nat.min_eq_left (by omega)] at entry
  obtain ⟨check, source, match_⟩ := owner _ mine
  obtain ⟨sock, es, read, view, split_⟩ := gone.row_before read' view'
  refine ⟨t, sock, es, met, pay, check, at_, slot, pos, mine, by rw [slot]; exact read, view, ?_, source, match_⟩
  rw [pos, coldWildcardGone_append, split_, coldWildcardGone, ← List.length_map (f := ColdWildcardManyDrop.entry),
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  exact entry

end RemovedIndices

#print axioms coldWildcardOwnReports_removed
#print axioms ColdWildcardFailedDrops.owner_at
#print axioms ColdWildcardFailedDrops.removed_entry
#print axioms ColdWildcardFailedDrops.removed_later

end StackGlue.Poll
