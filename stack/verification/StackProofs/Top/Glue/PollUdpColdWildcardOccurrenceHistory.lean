import StackProofs.Top.Glue.PollUdpColdWildcardState

open Aeneas Aeneas.Std fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Acceptance allocates the next index of an append-only ledger. Queue
positions can change without changing that index. -/
inductive ColdWildcardDisposition where
  | queued (position : Nat) (phase : ColdWildcardPhase)
  | owes (reason : fictionet_interface_datagrams.SendRefusal)
  | owesSize (limit : U32)
  | sent (source : addresses.Address) (wire : List U8)
  | refused (reason : fictionet_interface_datagrams.SendRefusal) (report : Ab)
  | doesNotFit

def ColdWildcardDisposition.terminal : ColdWildcardDisposition → Bool
  | .queued .. | .owes _ | .owesSize _ => false
  | .sent .. | .refused .. | .doesNotFit => true

structure ColdWildcardLedgerEntry where
  occurrence : ColdWildcardOccurrence
  disposition : ColdWildcardDisposition

/-- Move an existing occurrence. An internal reindexing step has no wildcard
event. Terminal entries have no outgoing move. -/
inductive ColdWildcardOccurrenceMove (occ : ColdWildcardOccurrence) :
    ColdWildcardDisposition → Option ColdWildcardEvent → ColdWildcardDisposition → Prop where
  | reindex (old new : Nat) (phase : ColdWildcardPhase) :
      ColdWildcardOccurrenceMove occ (.queued old phase) none (.queued new phase)
  | quietRecheck (pos : Nat) (phase : ColdWildcardPhase) (cfg : Cfg) :
      ColdWildcardOccurrenceMove occ (.queued pos phase) none
        (.queued (pos - 1) (if coldWildcardFallbackOk occ.family cfg.s4 cfg.s6 then .syncedHeld else .unchecked))
  | quietSizeReport (phase : ColdWildcardPhase) :
      ColdWildcardOccurrenceMove occ (.queued 0 phase) none .doesNotFit
  | stayUnchecked (old new : Nat) (live : UdpLiveCfg)
      (noSource : coldWildcardFallbackOk occ.family live.s4 live.s6 = false) :
      ColdWildcardOccurrenceMove occ (.queued old .unchecked)
        (some (.syncStayUnchecked occ old new live)) (.queued new .unchecked)
  | promoteHeld (old new : Nat) (phase : ColdWildcardPhase) (live : UdpLiveCfg)
      (held : coldWildcardFallbackOk occ.family live.s4 live.s6 = true) :
      ColdWildcardOccurrenceMove occ (.queued old phase)
        (some (.syncPromoteHeld occ old new live)) (.queued new .syncedHeld)
  | loseFallback (old new : Nat) (phase : ColdWildcardPhase) (live : UdpLiveCfg)
      (noSource : coldWildcardFallbackOk occ.family live.s4 live.s6 = false)
      (held : phase.queuedCheck = some .Held) :
      ColdWildcardOccurrenceMove occ (.queued old phase)
        (some (.syncLoseFallback occ old new live)) (.queued new .unchecked)
  | selectUnchecked (source : addresses.Address) :
      ColdWildcardOccurrenceMove occ (.queued 0 .unchecked)
        (some (.prepareSelectSource occ source)) (.queued 0 .unchecked)
  | selectHeld (old : ColdWildcardPhase) (source : addresses.Address)
      (held : old.queuedCheck = some .Held) :
      ColdWildcardOccurrenceMove occ (.queued 0 old)
        (some (.prepareSelectSource occ source)) (.queued 0 (.prepared source))
  | settle (source : addresses.Address) :
      ColdWildcardOccurrenceMove occ (.queued 0 (.prepared source)) none (.queued 0 .syncedHeld)
  | owed (pos : Nat) (phase : ColdWildcardPhase)
      (reason : fictionet_interface_datagrams.SendRefusal) :
      ColdWildcardOccurrenceMove occ (.queued pos phase)
        (some (.unsentRefusal occ reason)) (.owes reason)
  | sizeOwed (pos : Nat) (phase : ColdWildcardPhase) (live : UdpLiveCfg) (limit : U32) :
      ColdWildcardOccurrenceMove occ (.queued pos phase)
        (some (.syncDropUnfit occ pos live)) (.owesSize limit)
  | emit (phase : ColdWildcardPhase) (s4 : U32) (s6 : U128) (wire : List U8)
      (held : coldWildcardFallbackOk occ.family s4 s6 = true)
      (payload : wire.drop 8 = occ.payload) :
      ColdWildcardOccurrenceMove occ (.queued 0 phase)
        (some (.emitReachedSource occ (coldWildcardResolvedAddr occ.family s4 s6) wire))
        (.sent (coldWildcardResolvedAddr occ.family s4 s6) wire)
  | report (reason : fictionet_interface_datagrams.SendRefusal) :
      ColdWildcardOccurrenceMove occ (.owes reason)
        (some (.drainUnsentRefusal occ reason (.IpResult (some occ.slot) (.Refused reason))))
        (.refused reason (.IpResult (some occ.slot) (.Refused reason)))

  | sizeReport (limit : U32) :
      ColdWildcardOccurrenceMove occ (.owesSize limit) none
        (.refused (.TooLarge limit) (.Sent (.Refused .DoesNotFit)))

/-- An identifier is recorded on every transition, including silent FIFO
updates. Erasing it recovers the original wildcard event log. -/
inductive ColdWildcardOccurrenceAction where
  | accept (id : Nat) (occ : ColdWildcardOccurrence) (position : Nat)
  | move (id : Nat) (event : Option ColdWildcardEvent) (closes : Bool)

def ColdWildcardOccurrenceAction.erase : ColdWildcardOccurrenceAction → Option ColdWildcardEvent
  | .accept _ occ pos => some (.enqueueUnchecked occ pos)
  | .move _ event _ => event

def ColdWildcardOccurrenceAction.acceptedId : ColdWildcardOccurrenceAction → Option Nat
  | .accept id .. => some id
  | .move .. => none

def ColdWildcardOccurrenceAction.terminalId : ColdWildcardOccurrenceAction → Option Nat
  | .move id _ true => some id
  | _ => none

inductive ColdWildcardOccurrenceStep : List ColdWildcardLedgerEntry →
    ColdWildcardOccurrenceAction → List ColdWildcardLedgerEntry → Prop where
  | accept (entries : List ColdWildcardLedgerEntry) (occ : ColdWildcardOccurrence) (pos : Nat) :
      ColdWildcardOccurrenceStep entries (.accept entries.length occ pos)
        (entries ++ [⟨occ, .queued pos .unchecked⟩])
  | move {entries : List ColdWildcardLedgerEntry} {id : Nat} {entry : ColdWildcardLedgerEntry}
      {event : Option ColdWildcardEvent} {next : ColdWildcardDisposition}
      (lookup : entries[id]? = some entry)
      (move : ColdWildcardOccurrenceMove entry.occurrence entry.disposition event next) :
      ColdWildcardOccurrenceStep entries (.move id event next.terminal)
        (entries.set id { entry with disposition := next })

/-- Every accepted occurrence has a permanent ledger index. -/
inductive ColdWildcardOccurrenceRun : List ColdWildcardOccurrenceAction →
    List ColdWildcardLedgerEntry → Prop where
  | start : ColdWildcardOccurrenceRun [] []
  | step {history before action after} (earlier : ColdWildcardOccurrenceRun history before)
      (next : ColdWildcardOccurrenceStep before action after) :
      ColdWildcardOccurrenceRun (history ++ [action]) after

theorem ColdWildcardOccurrenceStep.keeps_occurrence
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after)
    {id : Nat} {entry : ColdWildcardLedgerEntry} (prior : before[id]? = some entry) :
    ∃ landed, after[id]? = some landed ∧ landed.occurrence = entry.occurrence := by
  cases step with
  | accept occ pos =>
      exact ⟨entry, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp prior).1).trans prior, rfl⟩
  | @move changed old event next found _ =>
      by_cases same : id = changed
      · subst changed
        have eq := Option.some.inj (found.symm.trans prior)
        have sameOccurrence := congrArg ColdWildcardLedgerEntry.occurrence eq
        exact ⟨{ old with disposition := next },
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp prior).1, sameOccurrence⟩
      · exact ⟨entry, (List.getElem?_set_ne (Ne.symm same)).trans prior, rfl⟩

theorem ColdWildcardOccurrenceRun.accepted_ids
    {events : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun events ledger) :
    events.filterMap ColdWildcardOccurrenceAction.acceptedId = List.range ledger.length := by
  induction run with
  | start => rfl
  | @step history before action after _ edge ih =>
      cases edge with
      | accept occ pos =>
          simpa [List.range_succ, ColdWildcardOccurrenceAction.acceptedId] using
            congrArg (· ++ [before.length]) ih
      | move _ _ =>
          rw [List.filterMap_append]
          simp [List.filterMap_cons, ColdWildcardOccurrenceAction.acceptedId, ih]

theorem ColdWildcardOccurrenceRun.accepted_occurrence
    {events : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun events ledger) {id : Nat} {entry : ColdWildcardLedgerEntry}
    (index : ledger[id]? = some entry) :
    ∃ position, .accept id entry.occurrence position ∈ events := by
  induction run generalizing id entry with
  | start => simp at index
  | @step history before action after _ step ih =>
      cases step with
      | accept occ pos =>
          by_cases old : id < before.length
          · rw [List.getElem?_append_left old] at index
            obtain ⟨position, accepted⟩ := ih index
            exact ⟨position, List.mem_append_left _ accepted⟩
          · have inside := (List.getElem?_eq_some_iff.mp index).1
            have exactId : id = before.length := by simp at inside; omega
            subst id
            rw [List.getElem?_append_right (by simp)] at index
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at index
            subst entry
            exact ⟨pos, List.mem_append_right _ List.mem_cons_self⟩
      | @move changed prior _ next found _ =>
          by_cases same : id = changed
          · subst changed
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at index
            obtain rfl := Option.some.inj index
            obtain ⟨position, accepted⟩ := ih found
            exact ⟨position, List.mem_append_left _ accepted⟩
          · rw [List.getElem?_set_ne (Ne.symm same)] at index
            obtain ⟨position, accepted⟩ := ih index
            exact ⟨position, List.mem_append_left _ accepted⟩

private theorem ColdWildcardOccurrenceMove.source_open
    {occ : ColdWildcardOccurrence} {before after : ColdWildcardDisposition}
    {event : Option ColdWildcardEvent} (move : ColdWildcardOccurrenceMove occ before event after) :
    before.terminal = false := by
  cases move <;> rfl

theorem ColdWildcardOccurrenceStep.keeps_terminal
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after)
    {id : Nat} {entry : ColdWildcardLedgerEntry}
    (lookup : before[id]? = some entry) (closed : entry.disposition.terminal = true) :
    after[id]? = some entry := by
  cases step with
  | accept occ pos =>
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).1).trans lookup
  | @move changed old _ _ found move =>
      by_cases same : id = changed
      · subst changed
        have eq := Option.some.inj (found.symm.trans lookup)
        rw [← eq, move.source_open] at closed
        cases closed
      · exact (List.getElem?_set_ne (Ne.symm same)).trans lookup

private theorem ColdWildcardOccurrenceStep.no_prior_terminal
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after)
    {id : Nat} {entry : ColdWildcardLedgerEntry}
    (lookup : before[id]? = some entry) (closed : entry.disposition.terminal = true) :
    action.terminalId ≠ some id := by
  cases step with
  | accept _ _ => intro impossible; cases impossible
  | @move changed old _ next found move =>
      intro terminal
      cases opens : next.terminal with
      | false => simp [ColdWildcardOccurrenceAction.terminalId, opens] at terminal
      | true =>
          have same : changed = id := by
            simpa [ColdWildcardOccurrenceAction.terminalId, opens] using terminal
          subst changed
          have eq := Option.some.inj (found.symm.trans lookup)
          rw [← eq, move.source_open] at closed
          cases closed

private theorem ColdWildcardOccurrenceStep.new_terminal
    {before after : List ColdWildcardLedgerEntry} {action : ColdWildcardOccurrenceAction}
    (step : ColdWildcardOccurrenceStep before action after)
    {id : Nat} (closed : action.terminalId = some id) :
    ∃ entry, after[id]? = some entry ∧ entry.disposition.terminal = true := by
  cases step with
  | accept _ _ => cases closed
  | @move changed old _ next found _ =>
      have inBounds := (List.getElem?_eq_some_iff.mp found).1
      cases tail : next.terminal with
      | false => simp [ColdWildcardOccurrenceAction.terminalId, tail] at closed
      | true =>
          have same : changed = id := by
            simpa [ColdWildcardOccurrenceAction.terminalId, tail] using closed
          subst changed
          exact ⟨{ old with disposition := next }, List.getElem?_set_self inBounds, tail⟩

/-- The chronological run has at most one terminal event for each acceptance,
and every terminal event remains visible at that same index. -/
theorem ColdWildcardOccurrenceRun.terminal_ids
    {events : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (run : ColdWildcardOccurrenceRun events ledger) :
    (events.filterMap ColdWildcardOccurrenceAction.terminalId).Nodup ∧
      ∀ id ∈ events.filterMap ColdWildcardOccurrenceAction.terminalId,
        ∃ entry, ledger[id]? = some entry ∧ entry.disposition.terminal = true := by
  induction run with
  | start => simp
  | @step history before action after _ edge ih =>
      rw [List.filterMap_append]
      cases last : action.terminalId with
      | none =>
          have one : [action].filterMap ColdWildcardOccurrenceAction.terminalId = [] := by
            simp [last]
          rw [one, List.append_nil]
          exact ⟨ih.1, fun id h => by
            obtain ⟨entry, found, closed⟩ := ih.2 id h
            exact ⟨entry, edge.keeps_terminal found closed, closed⟩⟩
      | some recent =>
          have one : [action].filterMap ColdWildcardOccurrenceAction.terminalId = [recent] := by
            simp [last]
          rw [one]
          constructor
          · apply List.nodup_append.mpr
            refine ⟨ih.1, by simp, ?_⟩
            intro id found b hb eq
            simp only [List.mem_singleton] at hb
            subst b
            subst id
            obtain ⟨entry, indexed, closed⟩ := ih.2 recent found
            exact edge.no_prior_terminal indexed closed last
          · intro id found
            rcases List.mem_append.mp found with old | lastId
            · obtain ⟨entry, indexed, closed⟩ := ih.2 id old
              exact ⟨entry, edge.keeps_terminal indexed closed, closed⟩
            · rw [List.mem_singleton] at lastId
              subst id
              exact edge.new_terminal last

#print axioms ColdWildcardOccurrenceStep.keeps_occurrence
#print axioms ColdWildcardOccurrenceRun.accepted_ids
#print axioms ColdWildcardOccurrenceRun.accepted_occurrence
#print axioms ColdWildcardOccurrenceRun.terminal_ids

end StackGlue.Poll
