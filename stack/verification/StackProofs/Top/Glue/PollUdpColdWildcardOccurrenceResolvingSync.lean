import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncEvents

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Follow the actual native slow sync through its first owed answer, the two
chronological drains, and every source recheck. The old resolving log, ordered
native report observations and returned queue all agree with the same stable
occurrence replay. -/
theorem ColdWildcardResolvingSynced.follow_occurrences
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n ss)
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (post' : List ColdWildcardManyDrop) (out : ColdWildcardResolvingHistory)
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry)
        (first : Option ColdWildcardOccurrenceSyncOwed) (removed : List ColdWildcardOccurrenceSyncReceipt)
        (kept : List ColdWildcardOccurrenceRecheckReceipt),
      ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post' esPre esPost oldAddrs ∧
      (∀ i, coldWildcardDropsAt post' i = coldWildcardDropsAt post i) ∧
      out.At udp c₀ facts₀ n ss' ∧
      out.base.tracked = coldWildcardSynced (udpSyncLive s.stack) (pre ++ post') history.base.tracked ∧
      out.base.refusal = none ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      moves.filterMap ColdWildcardOccurrenceAction.erase =
        coldWildcardResolvingSyncEvents (udpSyncLive s.stack) ss.udp.udp history.base.refusal pre post'
          history.base.tracked ∧
      out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = first.toList.map (·.id) ++ removed.map (·.id) ∧
      first.toList.map (fun r => (r.answer, r.occ)) ++ removed.map (fun r => (r.answer, r.tracked.occ)) =
        coldWildcardOwnReports
          (coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre ++ coldWildcardDropReports post') ∧
      kept.map (·.picked) = history.base.tracked.zipIdx.filter
        (fun e => decide (e.2 ∉ (coldWildcardSyncRemoved history.base.tracked pre post').map (·.index))) := by
  obtain ⟨post', exactSync, sameDrops, addrs', uPre, uSized, uDrained, _, _, _, _, _, _, report⟩ :=
    synced.report_receipt storage initial
  have oldReport := initial.2.2
  obtain ⟨_, _, oldState⟩ := oldReport
  obtain ⟨first, firstMoves, ready, firstAnswers, firstEvents, firstTerms, afterFirst, readyAligned,
      readySettled, _, _⟩ :=
    report.occurrence_owed_first oldState.body.report prior settled aligned
  obtain ⟨removed, drainMoves, drained, removalOrder, drainAnswers, drainEvents, drainTerms,
      afterDrain, drainSettled, removalReads, survivorInputs, drainFrame⟩ :=
    report.occurrence_removals_with_frame afterFirst readySettled readyAligned
  obtain ⟨kept, recheckMoves, next, keepOrder, checkEvents, checkTerms, afterRecheck, finalSettled,
      recheckReads, recheckFrame⟩ :=
    report.occurrence_rechecks readyAligned (fun _ _ read => ColdWildcardResolvingHistory.queued_check_at initial read)
      afterDrain drainSettled survivorInputs
  have postAligned := coldWildcardOccurrence_sync_aligned readyAligned report.split removed kept
    removalOrder keepOrder
    (fun r member => by obtain ⟨rank, read, _, _, after⟩ := removalReads r member; exact ⟨rank, read, after⟩)
    (fun r member => by obtain ⟨rank, read, after, _⟩ := recheckReads r member; exact ⟨rank, read, after⟩)
    drainFrame recheckFrame
  have nativeDrain := exactSync.occurrence_removal_events report removalOrder (fun r member => by
    obtain ⟨_, _, read, answer, _⟩ := removalReads r member
    exact ⟨read, answer⟩)
  let moves := firstMoves ++ drainMoves ++ recheckMoves
  have replayed : ColdWildcardOccurrenceRun (past ++ moves) next := by
    simpa only [moves, List.append_assoc] using afterRecheck
  have events : moves.filterMap ColdWildcardOccurrenceAction.erase =
      coldWildcardResolvingSyncEvents (udpSyncLive s.stack) ss.udp.udp history.base.refusal pre post'
        history.base.tracked := by
    simp only [moves, List.filterMap_append, firstEvents, drainEvents, nativeDrain, checkEvents,
      coldWildcardResolvingSyncEvents, List.append_assoc]
    rfl
  refine ⟨post', _, moves, next, first, removed, kept, exactSync, sameDrops, exactSync.at_,
    rfl, rfl, replayed, finalSettled, postAligned, events, ?_, ?_, ?_, keepOrder⟩
  · simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
      eventEq, List.filterMap_append, events]
  · simp only [moves, List.filterMap_append, firstTerms, drainTerms, checkTerms, List.append_nil]
  · rw [firstAnswers, drainAnswers]
    exact report.reports.symm

#print axioms ColdWildcardResolvingSynced.follow_occurrences

end StackGlue.Poll
