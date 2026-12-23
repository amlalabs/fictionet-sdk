import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment

open Aeneas Aeneas.Std fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

/-- The old wildcard events remain literal. A native Held birth has its own
event and records the reached source. -/
inductive ColdWildcardBirthEvent where
  | prior (event : ColdWildcardEvent)
  | enqueueHeld (occ : ColdWildcardOccurrence) (pos : Nat) (source : addresses.Address)

inductive ColdWildcardBirthAction where
  | prior (action : ColdWildcardOccurrenceAction)
  | acceptHeld (id : Nat) (occ : ColdWildcardOccurrence) (pos : Nat) (source : addresses.Address)

def ColdWildcardBirthAction.erase : ColdWildcardBirthAction → Option ColdWildcardBirthEvent
  | .prior action => action.erase.map .prior
  | .acceptHeld _ occ pos source => some (.enqueueHeld occ pos source)

def ColdWildcardBirthAction.acceptedId : ColdWildcardBirthAction → Option Nat
  | .prior action => action.acceptedId
  | .acceptHeld id .. => some id

def ColdWildcardBirthAction.terminalId : ColdWildcardBirthAction → Option Nat
  | .prior action => action.terminalId
  | .acceptHeld .. => none

def ColdWildcardBirthAction.acceptance : ColdWildcardBirthAction → Option (Nat × ColdWildcardOccurrence × Nat)
  | .prior (.accept id occ pos) | .acceptHeld id occ pos _ => some (id, occ, pos)
  | .prior (.move ..) => none

/-- A retained Held wildcard is allocated a new ID with its actual held
fallback. Existing step constructors and their original events stay intact. -/
inductive ColdWildcardBirthStep : List ColdWildcardLedgerEntry →
    ColdWildcardBirthAction → List ColdWildcardLedgerEntry → Prop where
  | prior {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
      (step : ColdWildcardOccurrenceStep before action after) : ColdWildcardBirthStep before (.prior action) after
  | acceptHeld (before : List ColdWildcardLedgerEntry) (occ : ColdWildcardOccurrence) (pos : Nat)
      (s4 : U32) (s6 : U128) (valid : coldWildcardFallbackOk occ.family s4 s6 = true) :
      ColdWildcardBirthStep before (.acceptHeld before.length occ pos (coldWildcardResolvedAddr occ.family s4 s6))
        (before ++ [⟨occ, .queued pos .syncedHeld⟩])

inductive ColdWildcardBirthRun : List ColdWildcardBirthAction → List ColdWildcardLedgerEntry → Prop where
  | start : ColdWildcardBirthRun [] []
  | step {past before action after} (earlier : ColdWildcardBirthRun past before)
      (next : ColdWildcardBirthStep before action after) :
      ColdWildcardBirthRun (past ++ [action]) after

theorem ColdWildcardOccurrenceRun.with_held_birth
    {trace : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun trace ledger) :
    ColdWildcardBirthRun (trace.map .prior) ledger := by
  induction run with
  | start => exact .start
  | step _ edge ih => simpa only [List.map_append, List.map_cons, List.map_nil] using
      ColdWildcardBirthRun.step ih (.prior edge)

theorem ColdWildcardBirthAction.erase_prior (trace : List ColdWildcardOccurrenceAction) :
    (trace.map ColdWildcardBirthAction.prior).filterMap ColdWildcardBirthAction.erase =
      (trace.filterMap ColdWildcardOccurrenceAction.erase).map ColdWildcardBirthEvent.prior := by
  rw [List.filterMap_map, List.map_filterMap]
  rfl

theorem ColdWildcardBirthStep.keeps_occurrence
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardBirthAction}
    (step : ColdWildcardBirthStep before action after) {id : Nat} {entry : ColdWildcardLedgerEntry}
    (read : before[id]? = some entry) : ∃ landed, after[id]? = some landed ∧ landed.occurrence = entry.occurrence := by
  cases step with
  | prior edge => exact edge.keeps_occurrence read
  | acceptHeld _ _ _ _ _ =>
      exact ⟨entry, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1).trans read, rfl⟩

/-- Old and Held births share one strictly increasing structural ID sequence. -/
theorem ColdWildcardBirthRun.accepted_ids
    {trace : List ColdWildcardBirthAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardBirthRun trace ledger) :
    trace.filterMap ColdWildcardBirthAction.acceptedId = List.range ledger.length := by
  induction run with
  | start => rfl
  | @step past before action after _ edge ih =>
      cases edge with
      | prior old =>
          cases old with
          | accept occ pos =>
              simpa [List.range_succ, ColdWildcardBirthAction.acceptedId, ColdWildcardOccurrenceAction.acceptedId] using
                congrArg (· ++ [before.length]) ih
          | move _ _ =>
              simp [List.filterMap_append, ColdWildcardBirthAction.acceptedId,
                ColdWildcardOccurrenceAction.acceptedId, ih]
      | acceptHeld _ _ _ _ _ =>
          simpa [List.range_succ, ColdWildcardBirthAction.acceptedId] using congrArg (· ++ [before.length]) ih

private theorem birth_or_old {before : List ColdWildcardLedgerEntry} {born : ColdWildcardLedgerEntry}
    {id : Nat} {entry : ColdWildcardLedgerEntry} (read : (before ++ [born])[id]? = some entry) :
    before[id]? = some entry ∨ (id = before.length ∧ entry = born) := by
  by_cases older : id < before.length
  · left
    simpa [List.getElem?_append_left older] using read
  · have within := (List.getElem?_eq_some_iff.mp read).1
    have last : id = before.length := by simp at within; omega
    subst id
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
    exact .inr ⟨rfl, (Option.some.inj read).symm⟩

/-- Each returned entry is tied to the same original acceptance and
position, including if an earlier acceptance used identical bytes. -/
theorem ColdWildcardBirthRun.accepted_occurrence
    {trace : List ColdWildcardBirthAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardBirthRun trace ledger) {id : Nat} {entry : ColdWildcardLedgerEntry}
    (read : ledger[id]? = some entry) :
    ∃ action ∈ trace, ∃ pos, action.acceptance = some (id, entry.occurrence, pos) := by
  induction run generalizing id entry with
  | start => simp at read
  | @step past before action after _ edge ih =>
      cases edge with
      | prior old =>
          cases old with
          | accept occ pos =>
              rcases birth_or_old read with older | ⟨rfl, rfl⟩
              · obtain ⟨seen, member, at_, seenAt⟩ := ih older
                exact ⟨seen, List.mem_append_left _ member, at_, seenAt⟩
              · exact ⟨.prior (.accept before.length occ pos), List.mem_append_right _ List.mem_cons_self, pos, rfl⟩
          | @move changed prior _ next found _ =>
              by_cases same : id = changed
              · subst changed
                rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at read
                obtain rfl := Option.some.inj read
                obtain ⟨seen, member, at_, seenAt⟩ := ih found
                exact ⟨seen, List.mem_append_left _ member, at_, seenAt⟩
              · rw [List.getElem?_set_ne (Ne.symm same)] at read
                obtain ⟨seen, member, at_, seenAt⟩ := ih read
                exact ⟨seen, List.mem_append_left _ member, at_, seenAt⟩
      | acceptHeld occ pos s4 s6 _ =>
          rcases birth_or_old read with older | ⟨rfl, rfl⟩
          · obtain ⟨seen, member, at_, seenAt⟩ := ih older
            exact ⟨seen, List.mem_append_left _ member, at_, seenAt⟩
          · exact ⟨.acceptHeld before.length occ pos (coldWildcardResolvedAddr occ.family s4 s6),
              List.mem_append_right _ List.mem_cons_self, pos, rfl⟩

/-- Adding a Held occurrence preserves the aligned native FIFO and report
slot. The order and identity of older entries are unchanged. -/
theorem ColdWildcardLedgerAlignment.accept_held
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked refusal) (occ : ColdWildcardOccurrence) (pos : Nat) :
    ColdWildcardLedgerAlignment (ledger ++ [⟨occ, .queued pos .syncedHeld⟩])
      (tracked ++ [⟨occ, pos, .syncedHeld⟩]) refusal := by
  constructor
  · rw [List.filterMap_append, aligned.queue]
    rfl
  · rw [List.filterMap_append, aligned.report]
    exact List.append_nil _

#print axioms ColdWildcardOccurrenceRun.with_held_birth
#print axioms ColdWildcardBirthAction.erase_prior
#print axioms ColdWildcardBirthStep.keeps_occurrence
#print axioms ColdWildcardBirthRun.accepted_ids
#print axioms ColdWildcardBirthRun.accepted_occurrence
#print axioms ColdWildcardLedgerAlignment.accept_held

end StackGlue.Poll
