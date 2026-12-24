import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment

open Aeneas Aeneas.Std fictionet_core UdpLayerSim UdpLayerTop
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A position in the ordered native tracker selects its structural ledger
index, also when the metadata and octets of two entries are the same. -/
theorem ColdWildcardLedgerAlignment.id_at_tracker_index
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × SendRefusal)} {index : Nat} {picked : ColdWildcardTracked}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (read : tracked[index]? = some picked) :
    ∃ (id : Nat), ledger[id]? = some ⟨picked.occ, .queued picked.pos picked.phase⟩ ∧
      ((ledger.take id).filterMap ColdWildcardLedgerEntry.tracked).length = index := by
  obtain ⟨bound, here⟩ := List.getElem?_eq_some_iff.mp read
  have drop : tracked.drop index = picked :: tracked.drop (index + 1) := by
    rw [List.drop_eq_getElem_cons bound, here]
  have split : tracked = tracked.take index ++ picked :: tracked.drop (index + 1) :=
    (List.take_append_drop index tracked).symm.trans (congrArg (tracked.take index ++ ·) drop)
  have selected := aligned
  rw [split] at selected
  obtain ⟨earlier, after, shape, prefixProjection, atId⟩ := selected.selected_id
  refine ⟨earlier.length, atId, ?_⟩
  rw [shape, List.take_append_length, prefixProjection, List.length_take, Nat.min_eq_left (by omega)]

private theorem ColdWildcardOccurrenceStep.terminal_origin
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after)
    {id : Nat} {entry : ColdWildcardLedgerEntry} (read : after[id]? = some entry)
    (terminal : entry.disposition.terminal = true) :
    action.terminalId = some id ∨ before[id]? = some entry := by
  cases step with
  | accept occ pos =>
      right
      by_cases h : id < before.length
      · rwa [List.getElem?_append_left h] at read
      · have bound := (List.getElem?_eq_some_iff.mp read).1
        rw [List.length_append, List.length_singleton] at bound
        have idEq : id = before.length := by omega
        subst id
        rw [List.getElem?_append_right (by simp)] at read
        simp at read
        rw [← read] at terminal
        cases terminal
  | @move changed old ev next found change =>
      by_cases same : id = changed
      · subst changed
        left
        have inside := (List.getElem?_eq_some_iff.mp found).1
        have eq := Option.some.inj ((List.getElem?_set_self inside).symm.trans read)
        rw [← eq] at terminal
        simp [ColdWildcardOccurrenceAction.terminalId, terminal]
      · exact .inr ((List.getElem?_set_ne (Ne.symm same)).symm.trans read)

/-- An entry can have a terminal status only if the exact ID has a terminal
transition in the trace. Together with `terminal_ids`, this makes the
chronological terminal readback exclusive and exhaustive. -/
theorem ColdWildcardOccurrenceRun.terminal_in_history
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun history ledger)
    {id : Nat} {entry : ColdWildcardLedgerEntry} (read : ledger[id]? = some entry)
    (terminal : entry.disposition.terminal = true) : id ∈ history.filterMap ColdWildcardOccurrenceAction.terminalId := by
  induction run with
  | start => cases read
  | step prior edge ih =>
      rcases edge.terminal_origin read terminal with action | earlier
      · simp [List.filterMap_append, action]
      · rw [List.filterMap_append]
        exact List.mem_append_left _ (ih earlier)

/-- A public occurrence has a physical FIFO position, a single native IP
refusal still owed, or a terminal send/refusal witnessed in the history. -/
theorem ColdWildcardOccurrenceRun.public_readback
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (run : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    {id : Nat} {entry : ColdWildcardLedgerEntry} (read : ledger[id]? = some entry) :
    (∃ pos, ColdWildcardOccurrenceAction.accept id entry.occurrence pos ∈ history) ∧
    match entry.disposition with
    | .queued position phase => ⟨entry.occurrence, position, phase⟩ ∈ tracked
    | .owes reason => owed = some (entry.occurrence, reason)
    | .sent .. | .refused .. | .doesNotFit => id ∈ history.filterMap ColdWildcardOccurrenceAction.terminalId := by
  refine ⟨run.accepted_occurrence read, ?_⟩
  have present : entry ∈ ledger := List.mem_iff_getElem?.mpr ⟨id, read⟩
  cases h : entry.disposition with
  | queued pos phase =>
      rw [← aligned.queue]
      exact List.mem_filterMap.mpr ⟨entry, present, by simp [ColdWildcardLedgerEntry.tracked, h]⟩
  | owes reason =>
      have real : (entry.occurrence, reason) ∈ owed.toList := by
        rw [← aligned.report]
        exact List.mem_filterMap.mpr ⟨entry, present, by simp [ColdWildcardLedgerEntry.owed, h]⟩
      simpa using real
  | _ => exact run.terminal_in_history read (by simp [h, ColdWildcardDisposition.terminal])

#print axioms ColdWildcardLedgerAlignment.id_at_tracker_index
#print axioms ColdWildcardOccurrenceRun.terminal_in_history
#print axioms ColdWildcardOccurrenceRun.public_readback

end StackGlue.Poll
