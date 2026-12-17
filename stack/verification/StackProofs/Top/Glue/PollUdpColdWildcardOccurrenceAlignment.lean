import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAccept

open Aeneas Aeneas.Std fictionet_core UdpLayerSim
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

def ColdWildcardLedgerEntry.tracked (entry : ColdWildcardLedgerEntry) : Option ColdWildcardTracked :=
  match entry.disposition with
  | .queued pos phase => some ⟨entry.occurrence, pos, phase⟩
  | _ => none

def ColdWildcardLedgerEntry.owed (entry : ColdWildcardLedgerEntry) :
    Option (ColdWildcardOccurrence × SendRefusal) :=
  match entry.disposition with
  | .owes reason => some (entry.occurrence, reason)
  | _ => none

/-- The ledger erases to the native tracker in order. A live refusal occupies
the same single native report slot. Temporary size drains carry their own
intermediate state until the native size answer is handed up. -/
structure ColdWildcardLedgerAlignment (ledger : List ColdWildcardLedgerEntry)
    (tracked : List ColdWildcardTracked) (owed : Option (ColdWildcardOccurrence × SendRefusal)) :
    Prop where
  queue : ledger.filterMap ColdWildcardLedgerEntry.tracked = tracked
  report : ledger.filterMap ColdWildcardLedgerEntry.owed = owed.toList

private theorem filterMap_split_at_result {α β : Type} (f : α → Option β)
    {input : List α} {older newer : List β} {selected : β}
    (split : input.filterMap f = older ++ selected :: newer) :
    ∃ before entry after, input = before ++ entry :: after ∧
      before.filterMap f = older ∧ f entry = some selected ∧ after.filterMap f = newer := by
  induction input generalizing older with
  | nil =>
      have positive : 0 < (older ++ selected :: newer).length := by simp
      rw [← split] at positive
      simp at positive
  | cons entry rest ih =>
      cases read : f entry with
      | none =>
          have restSplit : rest.filterMap f = older ++ selected :: newer := by simpa [read] using split
          obtain ⟨before, picked, after, restEq, pre, found, post⟩ := ih restSplit
          exact ⟨entry :: before, picked, after, by rw [restEq]; rfl, by simp [read, pre], found, post⟩
      | some seen =>
          cases older with
          | nil =>
              have actual : seen :: rest.filterMap f = selected :: newer := by simpa [read] using split
              obtain ⟨rfl, rfl⟩ := List.cons.inj actual
              exact ⟨[], entry, rest, rfl, rfl, read, rfl⟩
          | cons head tail =>
              have actual : seen :: rest.filterMap f = head :: (tail ++ selected :: newer) := by
                simpa [read] using split
              obtain ⟨rfl, restSplit⟩ := List.cons.inj actual
              obtain ⟨before, picked, after, restEq, pre, found, post⟩ := ih restSplit
              exact ⟨entry :: before, picked, after, by rw [restEq]; rfl, by simp [read, pre], found, post⟩

/-- Recover the ledger identifier from the native tracker's actual prefix
and selected position. The occurrence value is never searched for by
payload or endpoint equality. -/
theorem ColdWildcardLedgerAlignment.selected_id
    {ledger : List ColdWildcardLedgerEntry} {older newer : List ColdWildcardTracked}
    {selected : ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ selected :: newer) owed) :
    ∃ (earlier : List ColdWildcardLedgerEntry) (suffix : List ColdWildcardLedgerEntry),
      ledger = earlier ++ ⟨selected.occ, .queued selected.pos selected.phase⟩ :: suffix ∧
      earlier.filterMap ColdWildcardLedgerEntry.tracked = older ∧
      ledger[earlier.length]? = some ⟨selected.occ, .queued selected.pos selected.phase⟩ := by
  obtain ⟨pre, ⟨occ, disposition⟩, post, split, before, found, _⟩ :=
    filterMap_split_at_result ColdWildcardLedgerEntry.tracked aligned.queue
  cases disposition <;> simp [ColdWildcardLedgerEntry.tracked] at found
  cases found
  refine ⟨pre, post, split, before, ?_⟩
  rw [split, List.getElem?_append_right (by simp)]
  simp

theorem ColdWildcardLedgerAlignment.owed_id
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {occ : ColdWildcardOccurrence} {reason : SendRefusal}
    (aligned : ColdWildcardLedgerAlignment ledger tracked (some (occ, reason))) :
    ∃ id : Nat, ledger[id]? = some (⟨occ, .owes reason⟩ : ColdWildcardLedgerEntry) := by
  have found : (occ, reason) ∈ ledger.filterMap ColdWildcardLedgerEntry.owed := by
    rw [aligned.report]
    simp
  obtain ⟨⟨entryOcc, entryStatus⟩, member, same⟩ := List.mem_filterMap.mp found
  obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp member
  cases entryStatus <;> simp [ColdWildcardLedgerEntry.owed] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨id, read⟩

theorem ColdWildcardLedgerAlignment.remove_selected
    {ledger : List ColdWildcardLedgerEntry} {older newer : List ColdWildcardTracked}
    {selected : ColdWildcardTracked} {next : ColdWildcardDisposition}
    {newOwed : Option (ColdWildcardOccurrence × SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger (older ++ selected :: newer) none)
    (notQueued : (⟨selected.occ, next⟩ : ColdWildcardLedgerEntry).tracked = none)
    (ownsReport : (⟨selected.occ, next⟩ : ColdWildcardLedgerEntry).owed = newOwed) :
    ∃ id : Nat, ledger[id]? = some ⟨selected.occ, .queued selected.pos selected.phase⟩ ∧
      ColdWildcardLedgerAlignment (ledger.set id ⟨selected.occ, next⟩) (older ++ newer) newOwed := by
  obtain ⟨earlier, ⟨occ, disposition⟩, later, split, before, found, after⟩ :=
    filterMap_split_at_result ColdWildcardLedgerEntry.tracked aligned.queue
  cases disposition <;> simp [ColdWildcardLedgerEntry.tracked] at found
  cases found
  have noOtherReports := aligned.report
  rw [split] at noOtherReports
  simp only [List.filterMap_append, List.filterMap_cons, ColdWildcardLedgerEntry.owed,
    List.append_eq_nil_iff, Option.toList_none] at noOtherReports
  have selectedWrite :
      ledger.set earlier.length ⟨occ, next⟩ = earlier ++ ⟨occ, next⟩ :: later := by
    rw [split, List.set_append_right _ _ (by simp)]
    simp
  refine ⟨earlier.length, ?_, ?_⟩
  · rw [split, List.getElem?_append_right (by simp)]
    simp
  · constructor
    · rw [selectedWrite, List.filterMap_append, List.filterMap_cons, notQueued, before, after]
    · rw [selectedWrite, List.filterMap_append, List.filterMap_cons, ownsReport, noOtherReports.1]
      cases newOwed <;> simp [noOtherReports.2]

/-- Resolve the distinguished owed occurrence without changing the queue
projection or reporting a different ordinal. -/
theorem ColdWildcardLedgerAlignment.deliver_report
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {occ : ColdWildcardOccurrence} {reason : SendRefusal}
    (aligned : ColdWildcardLedgerAlignment ledger tracked (some (occ, reason))) :
    let report : Ab := .IpResult (some occ.slot) (.Refused reason)
    ∃ id : Nat, ledger[id]? = some ⟨occ, .owes reason⟩ ∧
      ColdWildcardLedgerAlignment (ledger.set id ⟨occ, .refused reason report⟩) tracked none := by
  obtain ⟨earlier, ⟨entryOcc, disposition⟩, later, split, before, found, after⟩ :=
    filterMap_split_at_result (older := []) (newer := []) ColdWildcardLedgerEntry.owed aligned.report
  cases disposition <;> simp [ColdWildcardLedgerEntry.owed] at found
  obtain ⟨rfl, rfl⟩ := found
  refine ⟨earlier.length, ?_, ?_⟩
  · rw [split, List.getElem?_append_right (by simp)]
    simp
  · constructor
    · rw [← aligned.queue, split, List.set_append_right _ _ (by simp)]
      simp only [Nat.sub_self, List.set_cons_zero, List.filterMap_append, List.filterMap_cons,
        ColdWildcardLedgerEntry.tracked]
    · rw [split, List.set_append_right _ _ (by simp)]
      simp only [Nat.sub_self, List.set_cons_zero, List.filterMap_append, List.filterMap_cons]
      change earlier.filterMap ColdWildcardLedgerEntry.owed ++ later.filterMap ColdWildcardLedgerEntry.owed = []
      rw [before, after]
      rfl

/-- The ledger built from the actual acceptance receipts has exactly the
native queued tracker, with no report already owed by that ledger. -/
theorem coldWildcardAcceptedEntries.aligned (observed : List (ColdWildcardOccurrence × Nat)) :
    ColdWildcardLedgerAlignment (coldWildcardAcceptedEntries observed)
      (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none := by
  constructor
  · simp [coldWildcardAcceptedEntries, List.filterMap_map, Function.comp_def,
      ColdWildcardLedgerEntry.tracked, List.filterMap_eq_map']
  · simp [coldWildcardAcceptedEntries, List.filterMap_map, Function.comp_def,
      ColdWildcardLedgerEntry.owed]

#print axioms ColdWildcardLedgerAlignment.selected_id
#print axioms ColdWildcardLedgerAlignment.owed_id
#print axioms ColdWildcardLedgerAlignment.remove_selected
#print axioms ColdWildcardLedgerAlignment.deliver_report
#print axioms coldWildcardAcceptedEntries.aligned

end StackGlue.Poll
