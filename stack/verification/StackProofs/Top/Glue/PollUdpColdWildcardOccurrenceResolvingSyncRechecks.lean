import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # The source checks of one slow sync in the occurrence ledger

Every queued entry keeps its identifier and its place in the queue. Its phase
becomes the one the check wrote, with one event in the log. Every other entry
stays as it is. -/

open Aeneas Aeneas.Std fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ledger entry after a source check with the sources of `live`. -/
def ColdWildcardLedgerEntry.rechecked (live : UdpLiveCfg) (entry : ColdWildcardLedgerEntry) :
    ColdWildcardLedgerEntry :=
  match entry.tracked with
  | some t => ⟨t.occ, .queued t.pos (t.rechecked live.s4 live.s6).phase⟩
  | none => entry

theorem ColdWildcardLedgerEntry.tracked_shape {entry : ColdWildcardLedgerEntry} {t : ColdWildcardTracked}
    (tracked : entry.tracked = some t) : entry = ⟨t.occ, .queued t.pos t.phase⟩ := by
  obtain ⟨occ, disposition⟩ := entry
  cases disposition <;> simp [ColdWildcardLedgerEntry.tracked] at tracked
  subst tracked
  rfl

private theorem recheck_move (live : UdpLiveCfg) (t : ColdWildcardTracked)
    (queued : t.phase.queuedCheck.isSome = true) :
    ColdWildcardOccurrenceMove t.occ (.queued t.pos t.phase)
      (some (coldWildcardRecheckEvent live t)) (.queued t.pos (t.rechecked live.s4 live.s6).phase) := by
  by_cases held : coldWildcardFallbackOk t.occ.family live.s4 live.s6 = true
  · simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, held] using
      (ColdWildcardOccurrenceMove.promoteHeld t.pos t.phase live held)
  · have noSource : coldWildcardFallbackOk t.occ.family live.s4 live.s6 = false :=
      Bool.eq_false_of_not_eq_true held
    cases old : t.phase with
    | unchecked =>
        simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, noSource, old] using
          (ColdWildcardOccurrenceMove.stayUnchecked t.pos live noSource)
    | syncedHeld | prepared _ =>
        have oldHeld : t.phase.queuedCheck = some .Held := by simp [old, ColdWildcardPhase.queuedCheck]
        simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, noSource, old] using
          (ColdWildcardOccurrenceMove.loseFallback t.pos t.phase live noSource oldHeld)
    | pendingUnsentRefusal _ => simp [old, ColdWildcardPhase.queuedCheck] at queued

private theorem apply_rechecks (live : UdpLiveCfg)
    {history : List ColdWildcardOccurrenceAction} {earlier : List ColdWildcardLedgerEntry}
    (remaining : List ColdWildcardLedgerEntry)
    (queued : ∀ t ∈ remaining.filterMap ColdWildcardLedgerEntry.tracked, t.phase.queuedCheck.isSome = true)
    (past : ColdWildcardOccurrenceRun history (earlier ++ remaining)) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase =
        coldWildcardSyncEvents live (remaining.filterMap ColdWildcardLedgerEntry.tracked) ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (earlier ++ remaining.map (·.rechecked live)) := by
  induction remaining generalizing earlier history with
  | nil => exact ⟨[], rfl, rfl, by simpa using past⟩
  | cons entry rest ih =>
    cases tracked : entry.tracked with
    | none =>
      have same_ : entry.rechecked live = entry := by simp [ColdWildcardLedgerEntry.rechecked, tracked]
      rw [List.filterMap_cons_none tracked] at queued ⊢
      obtain ⟨moves, events, open_, run⟩ := ih (earlier := earlier ++ [entry]) queued (by simpa using past)
      exact ⟨moves, events, open_, by simpa [same_] using run⟩
    | some t =>
      rw [List.filterMap_cons_some tracked] at queued ⊢
      obtain rfl := ColdWildcardLedgerEntry.tracked_shape tracked
      have found : (earlier ++ ⟨t.occ, .queued t.pos t.phase⟩ :: rest)[earlier.length]? =
          some (⟨t.occ, .queued t.pos t.phase⟩ : ColdWildcardLedgerEntry) := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have step := ColdWildcardOccurrenceRun.step past
        (.move found (recheck_move live t (queued t List.mem_cons_self)))
      rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self] at step
      have step : ColdWildcardOccurrenceRun
          (history ++ [.move earlier.length (some (coldWildcardRecheckEvent live t)) false])
          ((earlier ++ [⟨t.occ, .queued t.pos (t.rechecked live.s4 live.s6).phase⟩]) ++ rest) := by
        rw [List.append_assoc]; exact step
      obtain ⟨moves, events, open_, run⟩ := ih (fun u member => queued u (List.mem_cons_of_mem _ member)) step
      refine ⟨.move earlier.length (some (coldWildcardRecheckEvent live t)) false :: moves, ?_, ?_, ?_⟩
      · change coldWildcardRecheckEvent live t :: moves.filterMap ColdWildcardOccurrenceAction.erase = _
        rw [events]; rfl
      · exact open_
      · rw [List.append_assoc, List.append_assoc] at run
        exact run

/-- The ledger with its queued entries checked again names the same owed report, and
its queue is the tracker the sync leaves. -/
theorem ColdWildcardLedgerAlignment.synced (live : UdpLiveCfg)
    {ledger : List ColdWildcardLedgerEntry} {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed) :
    ColdWildcardLedgerAlignment (ledger.map (·.rechecked live)) (coldWildcardSynced live tracked) owed := by
  constructor
  · rw [← aligned.queue, coldWildcardSynced, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun entry _ => ?_
    obtain ⟨occ, disposition⟩ := entry
    cases disposition <;> rfl
  · rw [← aligned.report, List.filterMap_map]
    refine List.filterMap_congr fun entry _ => ?_
    obtain ⟨occ, disposition⟩ := entry
    cases disposition <;> rfl

/-- One check for every queued entry, in the order of the tracker. Identifiers do not
change, and no occurrence ends. -/
theorem ColdWildcardOccurrenceRun.synced (live : UdpLiveCfg)
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked}
    {owed : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (queued : ∀ t ∈ tracked, t.phase.queuedCheck.isSome = true) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = coldWildcardSyncEvents live tracked ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (history ++ moves) (ledger.map (·.rechecked live)) := by
  rw [← aligned.queue] at queued ⊢
  simpa using apply_rechecks live (earlier := []) ledger queued (by simpa using past)

#print axioms ColdWildcardLedgerAlignment.synced
#print axioms ColdWildcardOccurrenceRun.synced

end StackGlue.Poll
