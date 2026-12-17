import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSync
import StackProofs.Top.Glue.PollPublicSocketSyncApplication

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The exact public fast branch has no wildcard move. Slow sync keeps the
same native interface and returned sockets and supplies the chronological
drain witness, including its report order and stable occurrence readback. -/
theorem PublicSyncResolving.follow_occurrences
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history previousOut : ColdWildcardResolvingHistory} {previousReports : List (Ab × Option ColdWildcardOccurrence)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n before.sockets)
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after previousOut previousReports)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (out : ColdWildcardResolvingHistory) (reports : List (Ab × Option ColdWildcardOccurrence))
        (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry)
        (first : Option ColdWildcardOccurrenceSyncOwed) (removed : List ColdWildcardOccurrenceSyncReceipt),
      PublicSyncResolving tcp udp c₀ facts₀ n history before after out reports ∧
      out.At udp c₀ facts₀ n after.sockets ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧ ColdWildcardLedgerSizeSettled next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = first.toList.map (·.id) ++ removed.map (·.id) ∧
      first.toList.map (fun r => (r.answer, r.occ)) ++ removed.map (fun r => (r.answer, r.tracked.occ)) =
        coldWildcardOwnReports reports := by
  cases done with
  | fast branch =>
      cases branch with
      | fast tested generation unchanged =>
          subst after
          exact ⟨history, [], [], ledger, none, [], .fast (.fast tested generation rfl), initial,
            by simpa using prior, settled, aligned, by simpa using eventEq, rfl, rfl⟩
  | @slow pre post esPre esPost oldAddrs branch udpDone synced unowed =>
      obtain ⟨post', reached, moves, next, first, removed, _, exactSync, _, _, track, clean,
        replayed, finalSettled, finalAligned, events, _, terminal, answers, _⟩ :=
        synced.follow_occurrences storage initial prior settled aligned eventEq
      let reports := coldWildcardOwed before.sockets.udp.udp history.base.refusal ++ coldWildcardDropReports (pre ++ post')
      refine ⟨_, reports, moves, next, first, removed, .slow branch udpDone exactSync unowed, exactSync.at_,
        replayed, finalSettled, ?_, ?_, terminal, ?_⟩
      · rw [track, clean] at finalAligned
        exact finalAligned
      · simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, List.filterMap_append, events]
      · simpa only [reports, coldWildcardDropReports_append, List.append_assoc] using answers

#print axioms PublicSyncResolving.follow_occurrences

end StackGlue.Poll
