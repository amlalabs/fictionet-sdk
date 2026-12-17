import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAlignment

open Aeneas Aeneas.Std fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines.Storage StackEffect.StorageSliceVec
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem coldWildcardAcceptActions.accepted_ids (start : Nat) (observed : List (ColdWildcardOccurrence × Nat)) :
    (coldWildcardAcceptActions start observed).filterMap ColdWildcardOccurrenceAction.acceptedId =
      List.range' start observed.length := by
  induction observed generalizing start with
  | nil => rfl
  | cons item rest ih =>
      cases item
      simp [coldWildcardAcceptActions, ColdWildcardOccurrenceAction.acceptedId, ih, List.range'_succ]

/-- Later public cold sends append actual acceptances to any reached ledger.
Earlier acceptance and terminal IDs stay in the original prefix, and a native
owed report stays aligned while new physical FIFO entries are appended. -/
theorem PublicColdUdpSendRun.follow_occurrences
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {calls}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {tracked : List ColdWildcardTracked} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (native : PublicColdUdpSendRun udp before calls after)
    (past : ColdWildcardOccurrenceRun history ledger)
    (aligned : ColdWildcardLedgerAlignment ledger tracked owed)
    (queued : ColdWildcardManyRel (udpMemOf udp) cfg facts n before.udp ordinary pulls tracked owed
      (history.filterMap ColdWildcardOccurrenceAction.erase)) :
    ∃ observed, PublicColdUdpSendObservations udp before calls after observed ∧
      ((coldWildcardAcceptActions ledger.length observed).filterMap ColdWildcardOccurrenceAction.acceptedId =
        List.range' ledger.length calls.length) ∧
      (let added := coldWildcardAcceptActions ledger.length observed
       let newTracked := tracked ++ observed.map fun p => ⟨p.1, p.2, .unchecked⟩
       let next := ledger ++ coldWildcardAcceptedEntries observed
       ColdWildcardOccurrenceRun (history ++ added) next ∧
       ColdWildcardLedgerAlignment next newTracked owed ∧
       ColdWildcardManyRel (udpMemOf udp) cfg facts n after.udp ordinary pulls newTracked owed
         ((history ++ added).filterMap ColdWildcardOccurrenceAction.erase)) := by
  obtain ⟨observed, observations, length, reached⟩ := native.follow storage entries queued
  refine ⟨observed, observations, ?_, past.append_acceptances observed, ?_, ?_⟩
  · rw [coldWildcardAcceptActions.accepted_ids, length]
  · have new := coldWildcardAcceptedEntries.aligned observed
    exact ⟨by rw [List.filterMap_append, aligned.queue, new.queue],
      by rw [List.filterMap_append, aligned.report, new.report]; simp⟩
  · simpa only [List.filterMap_append, coldWildcardAcceptActions.erase] using reached

#print axioms PublicColdUdpSendRun.follow_occurrences

end StackGlue.Poll
