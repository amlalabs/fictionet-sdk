import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState

open Aeneas Aeneas.Std fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

/-- Only a queued occurrence has a physical position to move. The native
number of prior elements removed in its row determines its new index. -/
def ColdWildcardLedgerEntry.reindex (gone : Usize → Nat) (entry : ColdWildcardLedgerEntry) :
    ColdWildcardLedgerEntry :=
  match entry.disposition with
  | .queued pos phase => { entry with disposition := .queued (pos - gone entry.occurrence.slot) phase }
  | _ => entry

private theorem ColdWildcardOccurrenceRun.reindex_suffix (gone : Usize → Nat)
    {history : List ColdWildcardOccurrenceAction} {earlier : List ColdWildcardLedgerEntry}
    (tail : List ColdWildcardLedgerEntry)
    (run : ColdWildcardOccurrenceRun history (earlier ++ tail)) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (earlier ++ tail.map (·.reindex gone)) := by
  induction tail generalizing history earlier with
  | nil => exact ⟨[], rfl, rfl, by simpa using run⟩
  | cons first tail ih =>
      let shifted := first.reindex gone
      have payload : ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
          moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
          ColdWildcardOccurrenceRun (history ++ moves) ((earlier ++ [shifted]) ++ tail) := by
        have consecutive : (earlier ++ first :: tail)[earlier.length]? = some first := by
          rw [List.getElem?_append_right (by simp)]
          simp
        have replace : (earlier ++ first :: tail).set earlier.length shifted =
            (earlier ++ [shifted]) ++ tail := by
          rw [List.set_append_right _ _ (by simp)]
          simp [List.append_assoc]
        cases phase : first.disposition with
        | queued position check =>
            have reshuffle : shifted =
                { first with disposition := .queued (position - gone first.occurrence.slot) check } := by
              simp [shifted, ColdWildcardLedgerEntry.reindex, phase]
            let action := ColdWildcardOccurrenceAction.move earlier.length none false
            have after : ColdWildcardOccurrenceRun (history ++ [action])
                ((earlier ++ first :: tail).set earlier.length shifted) := by
              rw [reshuffle]
              exact .step run (.move consecutive (by
                rw [phase]
                exact .reindex position (position - gone first.occurrence.slot) check))
            exact ⟨[action], rfl, rfl, replace ▸ after⟩
        | owes _ | owesSize _ | sent _ _ | refused _ _ | doesNotFit =>
            have unchanged : shifted = first := by simp [shifted, ColdWildcardLedgerEntry.reindex, phase]
            exact ⟨[], rfl, rfl, by simpa [unchanged, List.append_assoc] using run⟩
      obtain ⟨stepMoves, silent, openOnly, firstMoved⟩ := payload
      obtain ⟨tailMoves, restSilent, restOpen, allMoved⟩ := ih firstMoved
      exact ⟨stepMoves ++ tailMoves, by simp [silent, restSilent], by simp [openOnly, restOpen],
        by simpa [shifted, List.append_assoc] using allMoved⟩

theorem ColdWildcardOccurrenceRun.reindex_nonterminal (gone : Usize → Nat)
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (ledger.map (·.reindex gone)) := by
  simpa using reindex_suffix gone (earlier := []) ledger (by simpa using run)

/-- Fold the silent position updates without changing the old wildcard log,
and without reopening any terminal disposition. -/
theorem ColdWildcardOccurrenceRun.reindex (gone : Usize → Nat)
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (ledger.map (·.reindex gone)) := by
  obtain ⟨moves, quiet, _, reached⟩ := run.reindex_nonterminal gone
  exact ⟨moves, quiet, reached⟩

private def reindexTracked (gone : Usize → Nat) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  { t with pos := t.pos - gone t.occ.slot }

theorem ColdWildcardLedgerAlignment.reindex (gone : Usize → Nat)
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed) :
    ColdWildcardLedgerAlignment (ledger.map (·.reindex gone)) (tracked.map (reindexTracked gone)) owed := by
  constructor
  · rw [← aligned.queue]
    clear aligned
    have one (entry : ColdWildcardLedgerEntry) :
        (entry.reindex gone).tracked = entry.tracked.map (reindexTracked gone) := by
      cases phase : entry.disposition <;>
        simp [ColdWildcardLedgerEntry.reindex, ColdWildcardLedgerEntry.tracked, reindexTracked, phase]
    induction ledger with
    | nil => rfl
    | cons entry tail ih =>
        simp only [List.map_cons, List.filterMap_cons, one]
        rw [ih]
        cases entry.tracked <;> rfl
  · rw [← aligned.report]
    clear aligned
    have one (entry : ColdWildcardLedgerEntry) : (entry.reindex gone).owed = entry.owed := by
      cases phase : entry.disposition <;>
        simp [ColdWildcardLedgerEntry.reindex, ColdWildcardLedgerEntry.owed, phase]
    induction ledger with
    | nil => rfl
    | cons entry tail ih =>
        simp only [List.map_cons, List.filterMap_cons, one, ih]

/-- With one head already accounted for as removed, its survivors inherit
exactly the native after-head positional shift. -/
theorem ColdWildcardLedgerAlignment.behind_head (slot : Usize)
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed) :
    ColdWildcardLedgerAlignment (ledger.map (·.reindex fun i => if i = slot then 1 else 0))
      (tracked.map (·.behindHead slot)) owed := by
  have positions : reindexTracked (fun i => if i = slot then 1 else 0) =
      ColdWildcardTracked.behindHead slot := by
    funext t
    by_cases same : t.occ.slot = slot
    · simp [reindexTracked, ColdWildcardTracked.behindHead, same]
    · simp [reindexTracked, ColdWildcardTracked.behindHead, same]
  exact positions ▸ aligned.reindex (fun i => if i = slot then 1 else 0)

#print axioms ColdWildcardOccurrenceRun.reindex
#print axioms ColdWildcardLedgerAlignment.behind_head

end StackGlue.Poll
