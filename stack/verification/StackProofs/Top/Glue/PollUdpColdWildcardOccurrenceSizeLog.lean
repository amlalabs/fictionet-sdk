import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceReadback

open Aeneas Aeneas.Std UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

private def owesSize (entry : ColdWildcardLedgerEntry) : Bool :=
  match entry.disposition with
  | .owesSize _ => true
  | _ => false

private def nextSizeMarker (id : Nat) (owed : Bool) (action : ColdWildcardOccurrenceAction) : Bool :=
  match action with
  | .move selected event terminal =>
      if selected = id then
        match event with
        | some (.syncDropUnfit ..) => true
        | _ => if terminal then false else owed
      else owed
  | .accept _ _ _ => owed

/-- Determine from the indexed action trace whether the actual size-drain
report of this acceptance is still open. A drop opens it and its terminal
report clears it. Other identities do not affect it. -/
def coldWildcardSizeReportOpen (id : Nat) (history : List ColdWildcardOccurrenceAction) : Bool :=
  history.foldl (nextSizeMarker id) false

private theorem marker_step {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after) (id : Nat) :
    nextSizeMarker id (before[id]?.any owesSize) action = after[id]?.any owesSize := by
  cases step with
  | accept occ pos =>
      by_cases old : id < before.length
      · rw [List.getElem?_append_left old]
        rfl
      · have oldRead : before[id]? = none := List.getElem?_eq_none (by omega)
        by_cases has : id < (before ++ [(⟨occ, .queued pos .unchecked⟩ : ColdWildcardLedgerEntry)]).length
        · have bound : id < before.length + 1 := by simpa using has
          have same : id = before.length := by omega
          rw [oldRead, same, List.getElem?_append_right (by simp)]
          simp [nextSizeMarker, owesSize]
        · have endRead : (before ++ [(⟨occ, .queued pos .unchecked⟩ : ColdWildcardLedgerEntry)])[id]? = none :=
            List.getElem?_eq_none (by omega)
          rw [oldRead, endRead]
          rfl
  | @move selected old evt next found move =>
      by_cases same : selected = id
      · subst selected
        have inside := (List.getElem?_eq_some_iff.mp found).1
        rw [found, List.getElem?_set_self inside]
        cases old
        cases move <;> simp [nextSizeMarker, owesSize, ColdWildcardDisposition.terminal]
      · rw [List.getElem?_set_ne same]
        simp [nextSizeMarker, same]

/-- The replay's transient size marker is determined exactly by the actions
of the same occurrence. This provides a checkable readback at all boundaries. -/
theorem ColdWildcardOccurrenceRun.size_marker_readback
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger) (id : Nat) :
    coldWildcardSizeReportOpen id history = ledger[id]?.any owesSize := by
  induction run with
  | start => rfl
  | step prior edge ih =>
      simp only [coldWildcardSizeReportOpen, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih, marker_step edge id]

/-- A boundary with no open native size report in its exact trace has no
internal size status left in any occurrence entry. -/
theorem ColdWildcardOccurrenceRun.size_settled_of_closed_log
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger)
    (closed : ∀ id, coldWildcardSizeReportOpen id history = false) : ColdWildcardLedgerSizeSettled ledger := by
  intro id occ limit read
  have equal := run.size_marker_readback id
  rw [closed id, read] at equal
  cases equal

#print axioms ColdWildcardOccurrenceRun.size_marker_readback
#print axioms ColdWildcardOccurrenceRun.size_settled_of_closed_log

end StackGlue.Poll
