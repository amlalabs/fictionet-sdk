import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceHeldBirth

set_option autoImplicit false

namespace StackGlue.Poll

private theorem source_open {occ : ColdWildcardOccurrence} {old new : ColdWildcardDisposition}
    {event : Option ColdWildcardEvent} (moved : ColdWildcardOccurrenceMove occ old event new) :
    old.terminal = false := by
  cases moved <;> rfl

private theorem legacy_terminal_step
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (edge : ColdWildcardOccurrenceStep before action after) {id : Nat}
    (closes : action.terminalId = some id) :
    ∃ old final, before[id]? = some old ∧ old.disposition.terminal = false ∧
      after[id]? = some final ∧ final.disposition.terminal = true := by
  cases edge with
  | accept _ _ => cases closes
  | @move changed old _ next found moved =>
      have oldOpen := source_open moved
      cases closed : next.terminal with
      | false => simp [ColdWildcardOccurrenceAction.terminalId, closed] at closes
      | true =>
          have same : changed = id := by simpa [ColdWildcardOccurrenceAction.terminalId, closed] using closes
          subst changed
          exact ⟨old, { old with disposition := next }, found, oldOpen,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, closed⟩

theorem ColdWildcardBirthStep.keeps_terminal
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardBirthAction}
    (edge : ColdWildcardBirthStep before action after) {id : Nat} {entry : ColdWildcardLedgerEntry}
    (read : before[id]? = some entry) (closed : entry.disposition.terminal = true) :
    after[id]? = some entry := by
  cases edge with
  | prior legacy => exact legacy.keeps_terminal read closed
  | acceptHeld _ _ _ _ _ => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1).trans read

private theorem held_terminal_step
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardBirthAction}
    (edge : ColdWildcardBirthStep before action after) {id : Nat}
    (closes : action.terminalId = some id) :
    ∃ old final, before[id]? = some old ∧ old.disposition.terminal = false ∧
      after[id]? = some final ∧ final.disposition.terminal = true := by
  cases edge with
  | prior legacy => exact legacy_terminal_step legacy closes
  | acceptHeld _ _ _ _ _ => cases closes

/-- Each literal terminal operation closes an open ordinal once. Earlier
terminals stay readable at their exact IDs through either kind of later birth. -/
theorem ColdWildcardBirthRun.terminal_ids
    {trace : List ColdWildcardBirthAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardBirthRun trace ledger) :
    (trace.filterMap ColdWildcardBirthAction.terminalId).Nodup ∧
      ∀ id ∈ trace.filterMap ColdWildcardBirthAction.terminalId,
        ∃ entry, ledger[id]? = some entry ∧ entry.disposition.terminal = true := by
  induction run with
  | start => simp
  | @step past before action after _ edge ih =>
      rw [List.filterMap_append]
      have keep : ∀ id ∈ past.filterMap ColdWildcardBirthAction.terminalId,
          ∃ entry, after[id]? = some entry ∧ entry.disposition.terminal = true := by
        intro id member
        obtain ⟨entry, read, done⟩ := ih.2 id member
        exact ⟨entry, edge.keeps_terminal read done, done⟩
      cases written : action.terminalId with
      | none => simpa [written] using And.intro ih.1 keep
      | some id =>
          obtain ⟨old, entry, previous, wasOpen, actual, done⟩ := held_terminal_step edge written
          have newId : id ∉ past.filterMap ColdWildcardBirthAction.terminalId := by
            intro duplicate
            obtain ⟨prior, read, closed⟩ := ih.2 id duplicate
            obtain rfl := Option.some.inj (read.symm.trans previous)
            rw [closed] at wasOpen
            cases wasOpen
          simp only [List.filterMap_cons, written, List.filterMap_nil]
          refine ⟨List.nodup_append.mpr ⟨ih.1, by simp, ?_⟩, ?_⟩
          · intro a seen b new eq
            have same := List.mem_singleton.mp new
            exact newId ((eq.trans same) ▸ seen)
          · intro picked member
            rcases List.mem_append.mp member with oldMember | newMember
            · exact keep picked oldMember
            · obtain rfl := List.mem_singleton.mp newMember
              exact ⟨entry, actual, done⟩

/-- A chronological continuation retains the actual intermediate ledgers
for silent position and phase updates as well as for visible events. -/
inductive ColdWildcardOccurrenceContinuation (start : List ColdWildcardLedgerEntry) :
    List ColdWildcardOccurrenceAction → List ColdWildcardLedgerEntry → Prop where
  | nil : ColdWildcardOccurrenceContinuation start [] start
  | step {past before action after} (earlier : ColdWildcardOccurrenceContinuation start past before)
      (next : ColdWildcardOccurrenceStep before action after) :
      ColdWildcardOccurrenceContinuation start (past ++ [action]) after

theorem ColdWildcardOccurrenceContinuation.follow_births
    {past : List ColdWildcardBirthAction} {moves : List ColdWildcardOccurrenceAction}
    {before after : List ColdWildcardLedgerEntry}
    (run : ColdWildcardBirthRun past before)
    (following : ColdWildcardOccurrenceContinuation before moves after) :
    ColdWildcardBirthRun (past ++ moves.map .prior) after := by
  induction following with
  | nil => simpa using run
  | step _ edge ih =>
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using
        ColdWildcardBirthRun.step ih (.prior edge)

theorem ColdWildcardOccurrenceContinuation.follow_unchecked
    {past moves : List ColdWildcardOccurrenceAction} {before after : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun past before)
    (following : ColdWildcardOccurrenceContinuation before moves after) :
    ColdWildcardOccurrenceRun (past ++ moves) after := by
  induction following with
  | nil => simpa using run
  | step _ edge ih =>
      simpa only [List.append_assoc] using ColdWildcardOccurrenceRun.step ih edge

#print axioms ColdWildcardBirthStep.keeps_terminal
#print axioms ColdWildcardBirthRun.terminal_ids
#print axioms ColdWildcardOccurrenceContinuation.follow_births
#print axioms ColdWildcardOccurrenceContinuation.follow_unchecked

end StackGlue.Poll
